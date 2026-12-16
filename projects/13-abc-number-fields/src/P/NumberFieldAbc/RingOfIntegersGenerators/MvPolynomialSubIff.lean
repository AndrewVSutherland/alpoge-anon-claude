import P.NumberFieldAbc.RingOfIntegersGenerators.HouseDegree
import P.NumberFieldAbc.RingOfIntegersGenerators.HuFractionalIdeal

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section ExpSymSubmoduleValuationSubringData
variable {R : Type} [CommRing R] {r : ℕ}

private lemma coeffIdentity_70 (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma mvPolynomialEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma aevalInProof_18 {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : DegreeCoeffCondition m p 0) :
    DegreeCoeffCondition m (aeval f p) 0 := by
  intro ν hν
  simp only [mvPolynomialEqZero_18]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hdegImpl : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [mvPolynomialEqZero_18] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma mvPolynomialIsHomogeneous_17 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma mvPolynomialIsHomogeneous_26 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma aevalEqP (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def mvPolynomialInProof_648 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma mvPolynomialEqSupport_12 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (mvPolynomialInProof_648 g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [mvPolynomialInProof_648, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma mvPolynomialLtM (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (mvPolynomialInProof_648 g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end ExpSymSubmoduleValuationSubringData

section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma valuePos_38 : 0 < finrankExp F := by
  unfold finrankExp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma houseLeR (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma genEqAeval (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ finrankExp F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hvImpl, aevalInProof_80⟩ :=
    hnormUnits F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hvImpl
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := aevalInProof_80 w
  rwa [he] at h

private lemma logBound_52 {γ : 𝓞 F} {β : ℝ} (hβ : finrankExp F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : finrankExp F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (houseBound w _) valuePos_38.le).trans hβ

private lemma qEqNatDegree (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : finrankExp F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := genEqAeval γ hγ c 0
  refine ⟨t, houseLeR _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (logBound_52 hβ w)

private lemma uNeIdeal (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : finrankExp F * house (γ : F) ≤ Real.exp β) (hSubringMembership_2 : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := genEqAeval γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have aevalInProof_80 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((logBound_52 hβ w).trans (Real.exp_le_exp.mpr hSubringMembership_2))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end primeAlgebraicNumbers

theorem arithmeticAllDegreesForm_52 : NumberFieldMvPolynomialCondition_44 := by
  intro F _ _ r m s i₁ i₂ γ β A hm hNeInProof hγ matrixInProof_954 hlinImpl hβ hSubringMembership_2
  choose a₀ P₀ hP₀ using hlinImpl
  choose τ hτ using qEqNatDegree γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := uNeIdeal γ hγ hβ hSubringMembership_2 (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    mvPolynomialInProof_25 s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else mvPolynomialInProof_648 (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => mvPolynomialInProof_648 (g i) m (fun c => -τ c)
  have hq2Impl : ∀ i, DegreeCoeffCondition 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, mvPolynomialEqZero_18]
  have hg2 : ∀ i, DegreeCoeffCondition 2 (g i) 0 := fun i => aevalInProof_18 L' (mvPolynomialIsHomogeneous_26 i₁ a) (hq2Impl i)
  have hAddLeL : ∀ i, aeval L (g i) = q i := fun i => aevalEqP i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → DegreeCoeffCondition m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, mvPolynomialEqSupport_12,
      mvPolynomialEqZero_18]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have hOneBound_24 : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := hOneBound_24
            leSupMemUnivLe := ?_
            hExpBound_3 := ?_
            hTotalDegreeLtM := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i hi2Impl
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, hi2Impl, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ hNeInProof.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, mvPolynomialLtM _ (by omega) _⟩
      rw [mvPolynomialEqSupport_12]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, mvPolynomialEqSupport_12]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := matrixInProof_954 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := aevalInProof_18 L (mvPolynomialIsHomogeneous_17 i₁ a) (hD i hi)
    have hkeyImpl : mvPolynomialInProof_120 i₁ a h i = mvPolynomialInProof_25 s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : mvPolynomialInProof_120 i₁ a h i = L i + aeval L (h i) := by
        simp [mvPolynomialInProof_120, L]
      rw [e1, map_sub, map_sub, hAddLeL, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : mvPolynomialInProof_25 s (P₀ i + P') = mvPolynomialInProof_25 s (P₀ i) + mvPolynomialInProof_25 s P' := by
      simp [mvPolynomialInProof_25, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [mvPolynomialEqZero_18] at h0
    rw [e2, hkeyImpl, coeff_sub, coeffIdentity_70, coeffIdentity_70, hP' ν hν, h0, sub_zero]

theorem arithmeticAllDegreesForm_33 : NumberFieldMvPolynomialCondition_44 := arithmeticAllDegreesForm_52

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def idealMvPolynomial_11 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma coeffEqZero_59 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ idealMvPolynomial_11 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma subIff_26 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    DegreeCoeffCondition m p q ↔ p - q ∈ idealMvPolynomial_11 R r m := by
  simp only [DegreeCoeffCondition, coeffEqZero_59, coeff_sub, sub_eq_zero]

private lemma ltOfLtOfLeLe_2 {k l : ℕ} (existsDenCast : k ≤ l) : idealMvPolynomial_11 R r l ≤ idealMvPolynomial_11 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ existsDenCast)

private lemma pMembership_12 (p : MvPolynomial (Fin r) R) : p ∈ idealMvPolynomial_11 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mulMemAdd_18 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ idealMvPolynomial_11 R r k) (hq : q ∈ idealMvPolynomial_11 R r l) : p * q ∈ idealMvPolynomial_11 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma mvPolynomialMembership_42 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ idealMvPolynomial_11 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constantCoeffEqZero_4 {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma powMemMul_13 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r k)
    (n : ℕ) : p ^ n ∈ idealMvPolynomial_11 R r (n * k) := by
  induction n with
  | zero => simpa using pMembership_12 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemAdd_18 ih hp

private lemma prodMemSum_14 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ idealMvPolynomial_11 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pMembership_12 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := powMemMul_13 (hA j) (d j)
    rw [mul_one] at h
    exact mulMemAdd_18 h ih

private lemma bindMembership_4 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ idealMvPolynomial_11 R r k) : bind₁ A p ∈ idealMvPolynomial_11 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_14 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma powMemAdd_4 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ idealMvPolynomial_11 R r 1) (hx : x ∈ idealMvPolynomial_11 R r 1) (hax : a - x ∈ idealMvPolynomial_11 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ idealMvPolynomial_11 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 hax (powMemMul_13 ha n)))
      (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 hx ih)) <;> omega

private lemma prodMemSum_12 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ idealMvPolynomial_11 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := powMemAdd_4 (hA j) (mvPolynomialMembership_42 j) (modInProof j) (d j)
    have h2 := powMemMul_13 (mvPolynomialMembership_42 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h1 (prodMemSum_14 hA s d)))
      (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h2 ih)) <;> omega

private lemma bindMemAdd {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r k) :
    bind₁ A p - p ∈ idealMvPolynomial_11 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_12 hA modInProof _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bindMemI {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def polynomialMvPolynomial_2 (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma bindIdentity_4 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    polynomialMvPolynomial_2 A p = p - bind₁ A p := rfl

private lemma powMemAdd_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r k) (n : ℕ) :
    (polynomialMvPolynomial_2 A ^ n) p ∈ idealMvPolynomial_11 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, bindIdentity_4, ← neg_sub, ← add_assoc]
    exact neg_mem (bindMemAdd hA modInProof ih)

private def mvPolynomialInProof_174 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, polynomialMvPolynomial_2 A ^ n) (X i)

private lemma mvPolynomialMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (i : Fin r) : mvPolynomialInProof_174 A m i ∈ idealMvPolynomial_11 R r 1 := by
  rw [mvPolynomialInProof_174, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    ltOfLtOfLeLe_2 (by omega) (powMemAdd_3 hA modInProof (mvPolynomialMembership_42 i) n)

private lemma bindMembership_2 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (mvPolynomialInProof_174 A m i) - X i ∈ idealMvPolynomial_11 R r m := by
  have key := mul_neg_geom_sum (polynomialMvPolynomial_2 A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - polynomialMvPolynomial_2 A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [mvPolynomialInProof_174, h, sub_sub_cancel_left]
  simpa using neg_mem (powMemAdd_3 hA modInProof (pMembership_12 (X i)) m)

private lemma bindMembership_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (mvPolynomialInProof_174 A m) y) - y ∈ idealMvPolynomial_11 R r m := by
  have h := bindMemI (A := fun i => bind₁ A (mvPolynomialInProof_174 A m i)) (B := X)
    (bindMembership_2 hA modInProof m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma xMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ idealMvPolynomial_11 R r m) : x ∈ idealMvPolynomial_11 R r m := by
  suffices ∀ k ≤ m, x ∈ idealMvPolynomial_11 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => pMembership_12 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (ltOfLtOfLeLe_2 hk hx)
      (bindMemAdd hA modInProof (ih (by omega)))

private lemma bindMembership_5 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (mvPolynomialInProof_174 A m) (bind₁ A y) - y ∈ idealMvPolynomial_11 R r m := by
  refine xMembership_30 hA modInProof ?_
  rw [map_sub]
  exact bindMembership_3 hA modInProof m (bind₁ A y)

private def mvPolynomialDvdAeval (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bindIdentity_5 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (mvPolynomialDvdAeval i₁ a) (bind₁ (mvPolynomialDvdAeval i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (mvPolynomialDvdAeval i₁ a) (mvPolynomialDvdAeval i₁ (-a) i)) = X := by
    funext i
    simp only [mvPolynomialDvdAeval, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma idealSubMemMem (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    mvPolynomialDvdAeval i₁ a j ∈ idealMvPolynomial_11 R r 1 :=
  Ideal.sub_mem _ (mvPolynomialMembership_42 j) (Ideal.mul_mem_left _ _ (mvPolynomialMembership_42 i₁))

private lemma aevalEqBind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (mvPolynomialInProof_120 i₁ a h) η = bind₁ (mvPolynomialDvdAeval i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem mvPolynomialSubIff : MvPolynomialMvPolynomialCondition_2 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ idealMvPolynomial_11 R r 2 := fun i => by simpa using subIff_26.1 (hh i)
  have hDerivIdentity : ∀ i, F i - X i ∈ idealMvPolynomial_11 R r 2 := fun i => by simpa [hF] using h2 i
  have hF1Impl : ∀ i, F i ∈ idealMvPolynomial_11 R r 1 := fun i =>
    Ideal.add_mem _ (mvPolynomialMembership_42 i) (ltOfLtOfLeLe_2 (by omega) (h2 i))
  have hΨ := mvPolynomialMembership_30 hF1Impl hDerivIdentity m
  refine ⟨fun i => bind₁ (mvPolynomialInProof_174 F m) (mvPolynomialDvdAeval i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constantCoeffEqZero_4 (bindMembership_4 hΨ (idealSubMemMem i₁ (-a) i))
  · exact constantCoeffEqZero_4 (bindMembership_4 (idealSubMemMem i₁ a) (hF1Impl i))
  · have e := bindIdentity_5 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact bindMembership_5 hF1Impl hDerivIdentity m η
  · have key := bindMembership_4 (idealSubMemMem i₁ a)
      (bindMembership_3 hF1Impl hDerivIdentity m (bind₁ (mvPolynomialDvdAeval i₁ (-a)) η))
    rw [map_sub, bindIdentity_5 ha] at key
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end Arithmetic.AllDegreesForm

end
