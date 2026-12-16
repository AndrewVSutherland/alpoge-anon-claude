import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree
import P.NumberFieldHouses.HouseAndTraceBounds.HnormUnits

noncomputable section
namespace Arithmetic.AllDegreesForm.CoeffAddConstantCoeffMapTheory
open NumberField Module MvPolynomial Finset Arithmetic.AllDegreesForm

section ExpSymSubmoduleValuationSubringData
variable {R : Type} [CommRing R] {r : ℕ}

theorem mvPolynomialEqZero_19 (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp

theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp

theorem coeffIdentity_166 (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp

theorem arithmeticAllDegreesForm_30 (m : ℕ) (f : MvPolynomial (Fin r) R) : DegreeCoeffCondition m f f := fun _ _ => rfl

theorem arithmeticAllDegreesForm_40 {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : DegreeCoeffCondition m f g) : DegreeCoeffCondition m g f :=
  fun κ hκ => (h κ hκ).symm

theorem arithmeticAllDegreesForm_34 {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : DegreeCoeffCondition m f g)
    (h' : DegreeCoeffCondition m g k) : DegreeCoeffCondition m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)

theorem coeffAdd {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCondition m f f')
    (hg : DegreeCoeffCondition m g g') : DegreeCoeffCondition m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]

theorem coeffMulSumCongr {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCondition m f f')
    (hg : DegreeCoeffCondition m g g') : DegreeCoeffCondition m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]

theorem succPowSucc_6 {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCondition m f f') (k : ℕ) :
    DegreeCoeffCondition m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact arithmeticAllDegreesForm_30 m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact coeffMulSumCongr ih hf

theorem prodMembership_4 {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, DegreeCoeffCondition m (f i) (f' i)) : DegreeCoeffCondition m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact arithmeticAllDegreesForm_30 m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact coeffMulSumCongr (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem aevalInProof_76 {r' : ℕ} {m : ℕ} {u v : Fin r' → MvPolynomial (Fin r) R}
    (h : ∀ i, DegreeCoeffCondition m (u i) (v i)) (η : MvPolynomial (Fin r') R) :
    DegreeCoeffCondition m (aeval u η) (aeval v η) := by
  induction η using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact arithmeticAllDegreesForm_30 m _
  | add p q hp hq => rw [map_add, map_add]; exact coeffAdd hp hq
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact coeffMulSumCongr hp (h n)

theorem coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCondition a f 0)
    (hg : DegreeCoeffCondition b g 0) : DegreeCoeffCondition (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, mvPolynomialEqZero_19]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hdegImpl : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, mvPolynomialEqZero_19, zero_mul]
  · rw [hg _ (by omega), mvPolynomialEqZero_19, mul_zero]

theorem ltOfLtOfLe_8 {a b : ℕ} {f : MvPolynomial (Fin r) R} (hf : DegreeCoeffCondition a f 0)
    (hab : b ≤ a) : DegreeCoeffCondition b f 0 :=
  fun κ hκ => hf κ (lt_of_lt_of_le hκ hab)

theorem subIff_27 {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    DegreeCoeffCondition m f g ↔ DegreeCoeffCondition m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [coeffIdentity_166, h κ hκ, sub_self, mvPolynomialEqZero_19]
  · intro h κ hκ; have := h κ hκ; rw [coeffIdentity_166, mvPolynomialEqZero_19, sub_eq_zero] at this; exact this

theorem aevalInProof_30 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : DegreeCoeffCondition m f 0) :
    DegreeCoeffCondition m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, DegreeCoeffCondition 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, mvPolynomialEqZero_19]
  have hpowImpl : ∀ i k, DegreeCoeffCondition k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih (h1 i)
  have hprodImpl : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      DegreeCoeffCondition (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact coeffMulSumEqZero (hpowImpl a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, DegreeCoeffCondition m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      DegreeCoeffCondition m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := coeffAdd (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have hdegImpl : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), mvPolynomialEqZero_19])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, hprodImpl κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp

theorem aevalInProof_6 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : DegreeCoeffCondition m f g) :
    DegreeCoeffCondition m (aeval Φ f) (aeval Φ g) := by
  rw [subIff_27, ← map_sub]; exact aevalInProof_30 hΦ (subIff_27.1 h)

theorem coeffMap {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : DegreeCoeffCondition m f g) : DegreeCoeffCondition m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]

theorem polynomialIdentity_10 {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem constantCoeffMapMapZeroGt {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : ConstantCoeffMvPolynomialCondition m Φ G) :
    ConstantCoeffMvPolynomialCondition m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, DegreeCoeffCondition m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := coeffMap φ (h.2 (X i)).1
      rwa [aeval_X, polynomialIdentity_10, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact arithmeticAllDegreesForm_30 m _
    | add p q hp hq => rw [map_add, map_add]; exact coeffAdd hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact coeffMulSumCongr hp (hX n)
  · have hX : ∀ i, DegreeCoeffCondition m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := coeffMap φ (h.2 (X i)).2
      rwa [aeval_X, polynomialIdentity_10, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact arithmeticAllDegreesForm_30 m _
    | add p q hp hq => rw [map_add, map_add]; exact coeffAdd hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact coeffMulSumCongr hp (hX n)

end ExpSymSubmoduleValuationSubringData

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem houseLeB_6 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ

theorem houseLeB_2 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine houseLeB_6 x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

theorem numberFieldEqZero : house (0 : F) = 0 := by simp [house]

theorem houseIdentity (x : F) : house (-x) = house x := by simp [house]

theorem houseLeOne : house (1 : F) ≤ 1 :=
  houseLeB_6 1 zero_le_one fun φ => by simp

theorem houseBound_7 (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  houseLeB_6 _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]

theorem houseBound_16 (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ finrankExp F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hvImpl, aevalInProof_80⟩ :=
    hnormUnits F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hvImpl
  have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  refine ⟨c, houseLeB_2 _ fun w => ?_⟩
  have h := aevalInProof_80 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ finrankExp F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (houseBound w _) hμ)

def piFinsetRange_2 (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm

theorem memImageMemPiFinsetMem {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ piFinsetRange_2 r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp

theorem cardLePow_48 (m : ℕ) : ((piFinsetRange_2 r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem cardLePow_55 {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => memImageMemPiFinsetMem (hs κ hκ)) (cardLePow_48 m)

theorem houseIdentity_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, numberFieldEqZero, zero_mul]

theorem valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ supportHouse_3 ℓ η := by
  classical
  rw [houseIdentity_4 ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))

theorem addBound_36 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f + g) ≤ supportHouse_3 ℓ f + supportHouse_3 ℓ g := by
  classical
  rw [houseIdentity_4 ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    houseIdentity_4 ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    houseIdentity_4 ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem unfoldSupportNegEq (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-f) = supportHouse_3 ℓ f := by
  unfold supportHouse_3
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, houseIdentity]

theorem subLeAdd_2 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f - g) ≤ supportHouse_3 ℓ f + supportHouse_3 ℓ g := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ g]; exact addBound_36 ℓ f (-g)

theorem sumBound_13 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouse_3]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)

theorem monomialLeHouse (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [houseIdentity_4 ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp

theorem mvPolynomialLeHouse (ℓ : ℝ) (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := monomialLeHouse (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h

theorem mulBoundInProof_10 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f * g) ≤ supportHouse_3 ℓ f * supportHouse_3 ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, supportHouse_3 ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (monomialLeHouse _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (sumBound_13 _ _ _).trans (sum_le_sum fun p _ =>
          (sumBound_13 _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = supportHouse_3 ℓ f * supportHouse_3 ℓ g := by rw [supportHouse_3, supportHouse_3, sum_mul_sum]

theorem mvPolynomialLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (mvPolynomialLeHouse ℓ 1).trans houseLeOne

theorem powBoundInProof_62 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (f ^ k) ≤ supportHouse_3 ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact mvPolynomialLeOne_3 ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_41 _ _))

theorem prodBound_2 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact mvPolynomialLeOne_3 ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (mulBoundInProof_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 _ _))

theorem aevalLeSupport_2 (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (hdegImpl : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, supportHouse_3 ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    supportHouse_3 ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have htermImpl : ∀ κ ∈ p.support, supportHouse_3 ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (mulBoundInProof_10 _ _ _).trans ?_
    refine mul_le_mul ((mvPolynomialLeHouse _ _).trans (hc κ)) ?_ (valueNonneg_41 _ _) hc0
    refine (prodBound_2 _ _ _).trans ?_
    calc ∏ i ∈ κ.support, supportHouse_3 ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
            (powBoundInProof_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (hdegImpl κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc supportHouse_3 ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, supportHouse_3 ℓ (aeval y (monomial κ (p.coeff κ))) := sumBound_13 _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum htermImpl
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (cardLePow_55 _ hdegImpl) (by positivity)
    _ = _ := by ring

end PairFilterLogUpdateCommData

end Arithmetic.AllDegreesForm.CoeffAddConstantCoeffMapTheory
