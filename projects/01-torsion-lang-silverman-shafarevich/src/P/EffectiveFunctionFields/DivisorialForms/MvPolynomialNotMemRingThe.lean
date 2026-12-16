module
public import P.EffectiveFunctionFields.DivisorialForms.GenRootAlgebraMapWeightedDataZeta
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat Pointwise

variable {g M : ℕ}

private theorem boundedDegree {σ : Type} {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial σ ℤ} (h : Bounded a F) :
    Bounded b F :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem boundedDegreeMvPolynomial {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hab hb, hz⟩

private theorem polynomialLePow_7 {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((Polynomial.cyclotomic n ℤ).coeff i).natAbs ≤ 2 ^ n := by
  have hm := Polynomial.cyclotomic.monic n ℤ
  have hroots : ∀ z ∈ ((Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.map_cyclotomic] at hz
    have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
    rw [Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero n ℂ), Polynomial.isRoot_cyclotomic_iff] at hz
    exact (hz.norm'_eq_one hn.ne').le
  have h := Polynomial.coeff_le_of_roots_le i hm (IsAlgClosed.splits _) hroots
  rw [Polynomial.coeff_map, one_pow, one_mul, eq_intCast, Complex.norm_intCast] at h
  have h2 : (((Polynomial.cyclotomic n ℤ).natDegree.choose i : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num)
      ((Polynomial.natDegree_cyclotomic n ℤ).le.trans (Nat.totient_le n)))
  have h3 : (((Polynomial.cyclotomic n ℤ).coeff i).natAbs : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans h2
  exact_mod_cast h3

private def arithmeticAbelianHeights_200 (g : ℕ) : FractionRingSubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g := fractionRingSubalgebraOpens g

private theorem cardCarrierEqIdealIdentity (P : GenRootAlgebraMapWeightedData g M) :
    evalEqZero_4 (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) = P.idealIdentity_3 := by
  ext G
  have h : aeval (fun l => arithmeticAbelianHeights_200 g (P.cardCarrier l)) G = arithmeticAbelianHeights_200 g (aeval P.cardCarrier G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  change aeval (fun l => arithmeticAbelianHeights_200 g (P.cardCarrier l)) G = 0 ↔ _
  rw [h, map_eq_zero_iff _ (arithmeticAbelianHeights_200 g).injective, P.idealIffAeval]

private theorem cardCarrierIdentity (P : GenRootAlgebraMapWeightedData g M) (k : Type) [Field k] (ω : k) :
    detLogIff (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) (X (Sum.inr P.root)) ω = idealMvPolynomial_38 P k ω := by
  rw [detLogIff, cardCarrierEqIdealIdentity]
  rfl

private theorem aevalEqWeightedHomogeneous_2 {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have hi0Impl : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 hi0Impl).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem expBoundCardCarrier (P : GenRootAlgebraMapWeightedData g M) (s : P.CardCarrier) :
    SubalgebraOpensAlgebraMapCondition (P.expBound s) (P.cardCarrier s) := by
  cases s with
  | inl a => exact algebraMapSubalgebraOpens_3 (expInProof_23 M a)
  | inr y => exact P.genInProof_5 y

private def mvPolynomialCardCarrier_6 (P : GenRootAlgebraMapWeightedData g M) (R : Type) [CommRing R] :
    MvPolynomial P.CardCarrier R →ₐ[R] MvPolynomial P.CardCarrier R :=
  aeval fun i => if P.expBound i = 0 then X i else 0

private theorem idealIdentityMembership_2 (P : GenRootAlgebraMapWeightedData g M) {G : MvPolynomial P.CardCarrier ℤ} (hG : G ∈ P.idealIdentity_3) :
    mvPolynomialCardCarrier_6 P ℤ G ∈ P.idealIdentity_3 := by
  rw [mvPolynomialCardCarrier_6, aevalEqWeightedHomogeneous_2, P.idealIffAeval]
  exact aevalEqZero_25 (expBoundCardCarrier P) ((P.idealIffAeval G).1 hG) 0

private theorem valueEqZero_724 (P : GenRootAlgebraMapWeightedData g M) {G : MvPolynomial P.CardCarrier ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.expBound d) : mvPolynomialCardCarrier_6 P ℤ G = 0 := by
  classical
  rw [mvPolynomialCardCarrier_6, aevalEqWeightedHomogeneous_2, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem mvPolynomialIdentity_261 (P : GenRootAlgebraMapWeightedData g M) (k : Type) [CommRing k] (G : MvPolynomial P.CardCarrier ℤ) :
    mvPolynomialCardCarrier_6 P k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (mvPolynomialCardCarrier_6 P ℤ G) := by
  set f := (mvPolynomialCardCarrier_6 P k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (mvPolynomialCardCarrier_6 P ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', mvPolynomialCardCarrier_6, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem comapBound_16 (P : GenRootAlgebraMapWeightedData g M) {k : Type} [Field k] (ω : k) :
    idealMvPolynomial_38 P k ω ≤ (idealMvPolynomial_38 P k ω).comap (mvPolynomialCardCarrier_6 P k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, mvPolynomialIdentity_261]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (idealIdentityMembership_2 P hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : mvPolynomialCardCarrier_6 P k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [mvPolynomialCardCarrier_6, GenRootAlgebraMapWeightedData.expBound, P.hRootEqZero]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem idealNeTop (P : GenRootAlgebraMapWeightedData g M) {k : Type} [Field k] (ω : k)
    [Nontrivial (MvPolynomial P.CardCarrier k ⧸ idealMvPolynomial_38 P k ω)]
    {G₁ G₂ : MvPolynomial P.CardCarrier ℤ} {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hG₁ : G₁.IsWeightedHomogeneous P.expBound d₁) (hG₂ : G₂.IsWeightedHomogeneous P.expBound d₂) :
    Ideal.span {Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  let π := Ideal.quotientMap (idealMvPolynomial_38 P k ω) (mvPolynomialCardCarrier_6 P k).toRingHom
    (comapBound_16 P ω)
  have hkerImpl : ∀ (G : MvPolynomial P.CardCarrier ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.expBound d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvPolynomialIdentity_261,
      valueEqZero_724 P hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact hkerImpl G₁ d₁ h₁ hG₁; exact hkerImpl G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.CardCarrier k ⧸ idealMvPolynomial_38 P k ω) ∈ RingHom.ker π :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private theorem sequenceIsRegular {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have hspanImpl : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ hspanImpl).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem idealIff_12 {R : Type*} [CommRing R] (F : Ideal R) (a t : R) :
    Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F t) = 0 ↔
      t ∈ F ⊔ Ideal.span {a} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

private theorem isSMulRegularIdeal {R : Type*} [CommRing R] {F : Ideal R} {a b : R}
    (h : ∀ x, b * x ∈ F ⊔ Ideal.span {a} → x ∈ F ⊔ Ideal.span {a}) :
    IsSMulRegular ((R ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F b) := by
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, idealIff_12] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, idealIff_12]
  exact h _ hz

theorem mvPolynomialNotMemRingThe {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M}
    {s B : ℕ} (hP : LevelSizedElimConeData P s) (hsB : s ≤ B) (hgood : ArithmeticAbelianHeightsCondition_13 g M)
    {σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M} {n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ}
    (pairInProof_27 : ExpAlgebraMapCondition P σ₀ n₂)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    (hsizeInProof_2 : ∀ f, Bounded B (W f)) (D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ)
    (hD : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E))
    (hDb : ∀ E, Bounded B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.CardCarrier ℤ)
    (hch : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
      aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n))
    (boundedDegree_144 : ∀ k, Bounded B (ch k))
    (k₁ k₂ : Fin r) (hk₁ : aeval P.cardCarrier (ch k₁) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1)
    (hk₂ : aeval P.cardCarrier (ch k₂) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂))
    (hh₁ : (ch k₁).IsWeightedHomogeneous P.expBound (4 ^ g)) (hh₂ : (ch k₂).IsWeightedHomogeneous P.expBound (4 ^ g)) :
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        (idealMvPolynomial_38 P k ω).IsPrime ∧
        (∀ k', ch k' ∉ P.idealIdentity_3 → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ idealMvPolynomial_38 P k ω) ∧
        (∀ f, W f ∉ P.idealIdentity_3 → MvPolynomial.map (Int.castRingHom k) (W f) ∉ idealMvPolynomial_38 P k ω) ∧
        (∀ E, D E ∉ P.idealIdentity_3 → MvPolynomial.map (Int.castRingHom k) (D E) ∉ idealMvPolynomial_38 P k ω) ∧
        RingTheory.Sequence.IsRegular (MvPolynomial P.CardCarrier k ⧸ idealMvPolynomial_38 P k ω)
          [Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
            Ideal.Quotient.mk (idealMvPolynomial_38 P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))] := by
  classical
  have absoluteValueInProof_13 : MvPolynomialPolynomialCondition_8 G := hT.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, y, hy, hfam⟩ := hP.sized
  let MatrixMulApplyCondition : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy
  let w : P.CardCarrier → SubalgebraOpensCarrier g := fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)
  set b := G^[2] B with hcposInProof_3
  have hg2 : 2 ≤ g := hgood.1
  have hM0Impl : 0 < M := hgood.2.1
  have hslImpl := hP.level
  have hBBound_6 : B ≤ b := hG.bLePow 2 B
  have hsbImpl : s ≤ b := hsB.trans hBBound_6
  have h8Impl : 8 ≤ G^[1] B := by
    refine le_trans ?_ (hG.2 B)
    calc 8 ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hLogIdentity_129 : M ^ 2 ≤ G^[1] B := hG.derivIdealSheafIterate_pow_le (i := 0) (by simp; omega) (by simp; omega)
  have hPowEqMulLeMulOfNonnegLeft : 8 * M ^ 2 ≤ b := hG.mulLeMax (i := 1) h8Impl hLogIdentity_129
  have hFamEqBy_5 : MatrixMulApplyCondition.FamImpl b w := by
    refine ⟨hfam.1.trans hsbImpl, le_trans ?_ (hfam.2.1.trans hsbImpl), fun l => algOfSize hsbImpl (hfam.2.2 (Sum.inl l))⟩
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have hu : Bounded b (X (Sum.inr P.root) : MvPolynomial P.CardCarrier ℤ) := boundedDegreeMvPolynomial (by omega) _
  have hPolynomialIdentity_12 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).Monic := Polynomial.cyclotomic.monic _ ℤ
  have hNatDegreeLeG : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ b :=
    ((Polynomial.natDegree_cyclotomic _ ℤ).le.trans (Nat.totient_le _)).trans hPowEqMulLeMulOfNonnegLeft
  have coeffInProof_58 : ∀ i, ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).coeff i).natAbs ≤ 2 ^ b := fun i =>
    (polynomialLePow_7 (by positivity) i).trans (Nat.pow_le_pow_right (by norm_num) hPowEqMulLeMulOfNonnegLeft)
  have hζ : IsPrimitiveRoot (w (Sum.inr P.root)) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
    push_cast at h
    have h' := h.map_of_injective ((arithmeticAbelianHeights_200 g).comp (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g))).injective
    convert h' using 1
    simp only [w, GenRootAlgebraMapWeightedData.cardCarrier, Sum.elim_inr, P.generalPosition, expInProof_7]
    rfl
  have hrel : Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.CardCarrier ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      evalEqZero_4 w := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (by positivity))
  have hcx : ∀ ω : ℂ, Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (detLogIff w (X (Sum.inr P.root)) ω).IsPrime := fun ω hω => by
    rw [cardCarrierIdentity]
    exact isPrimeInProof_13 hgood P ω hω
  have key := absoluteValueInProof_13 MatrixMulApplyCondition b P.CardCarrier w (X (Sum.inr P.root)) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) hFamEqBy_5 hu hPolynomialIdentity_12 hNatDegreeLeG
    coeffInProof_58 hrel hcx
  have hBaseMembership : G b = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun p hp coprimeCard => ?_⟩
  have hbpImpl : b < p := by
    by_contra hle
    exact coprimeCard (Nat.dvd_factorial hp.pos ((not_lt.1 hle).trans (hBaseMembership ▸ (hG.valuationStrictBound_2 b).le)))
  have hPBound_5 : ¬p ∣ 8 * M ^ 2 := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  have hk : ((G b)! : k) ≠ 0 := by
    rw [hBaseMembership, Ne, CharP.cast_eq_zero_iff k p]
    exact coprimeCard
  obtain ⟨hprime, hout⟩ := key k ω hk hω
  rw [cardCarrierIdentity] at hprime hout
  have hSigmaIdentity_2 : ∀ h, Bounded B h → h ∉ P.idealIdentity_3 →
      MvPolynomial.map (Int.castRingHom k) h ∉ idealMvPolynomial_38 P k ω := fun h hb hn =>
    (hout h (boundedDegree hBBound_6 hb) (by rwa [cardCarrierEqIdealIdentity])).1
  have hc₁ : ch k₁ ∉ P.idealIdentity_3 := by
    rw [P.idealIffAeval, hk₁]
    exact fun h => pairInProof_27.2.2.1 ((map_eq_zero_iff _ (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))).1 h)
  refine ⟨hprime, fun k' hk' => hSigmaIdentity_2 _ (boundedDegree_144 k') hk', fun f hf => hSigmaIdentity_2 _ (hsizeInProof_2 f) hf,
    fun E hE => hSigmaIdentity_2 _ (hDb E) hE, ?_⟩
  have hreg := (hout (ch k₁) (boundedDegree hBBound_6 (boundedDegree_144 k₁)) (by rwa [cardCarrierEqIdealIdentity])).2 (ch k₂)
    (boundedDegree hBBound_6 (boundedDegree_144 k₂)) (aevalGtCardCarrier pairInProof_27 (ch k₁) (ch k₂) hk₁ hk₂)
  have : IsDomain (MvPolynomial P.CardCarrier k ⧸ idealMvPolynomial_38 P k ω) := Ideal.Quotient.isDomain _
  refine sequenceIsRegular ?_ (isSMulRegularIdeal hreg)
    (idealNeTop P ω (by positivity) (by positivity) hh₁ hh₂)
  intro x y hxy
  exact mul_left_cancel₀ (fun h0 => hSigmaIdentity_2 _ (boundedDegree_144 k₁) hc₁ (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxy

end Arithmetic.AbelianHeights.SizedThetaPresentations
