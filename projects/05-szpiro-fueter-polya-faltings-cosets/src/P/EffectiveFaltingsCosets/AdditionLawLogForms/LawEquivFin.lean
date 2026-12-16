module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.AevalIdentity
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.SupportSumLogHeight
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace MvPolynomialLawCondition_2
open MvPolynomial NumberField Module

variable {k : Type} [Field k] {r : ℕ}

private theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem totalDegreeIsHomogeneous {q : MvPolynomial (Fin (r + 1)) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (c N : ℕ) (b : Fin (r + 1)) (hc : 0 < c) (hN : c * q.totalDegree ≤ N) :
    (q ^ c * X b ^ (N - c * q.totalDegree)).IsHomogeneous N := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_pow hc.ne', zero_mul]
    exact isHomogeneous_zero _ _ _
  · have ht := hq.totalDegree h0
    have := (hq.pow c).mul (isHomogeneous_X_pow b (N - c * q.totalDegree))
    convert this using 1
    rw [ht] at hN ⊢
    rw [mul_comm n c]
    exact (Nat.add_sub_cancel' hN).symm

private theorem lawIsHomogeneous {ι₁ : Type} {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    (hPowEqMatrix : ∀ j, ∃ n, (wittVector_3 (law j o)).IsHomogeneous n) (wittVectorLaw : ∀ j, (wittVector_3 (law j o)).totalDegree ≤ g)
    (hσ : Homogeneous σ) (lawInProof_5 : ∀ i, (σ i).totalDegree ≤ g) (κ) :
    (mvPolynomialInProof_562 g o law σ κ).IsHomogeneous (2 * g) := by
  rcases κ with ⟨j, b⟩ | ⟨i, l⟩
  · obtain ⟨n, hn⟩ := hPowEqMatrix j
    exact totalDegreeIsHomogeneous hn 2 (2 * g) b (by norm_num) (by have := wittVectorLaw j; omega)
  · obtain ⟨n, hn⟩ := hσ i
    have := totalDegreeIsHomogeneous hn 1 (2 * g) l one_pos (by have := lawInProof_5 i; omega)
    simpa [mvPolynomialInProof_562] using this

private theorem aevalNeZero_81 (S : UltrafilterTendstoTendstoCharZero) {m : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    {ι₁ : Type} {law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hσ : Homogeneous σ) (hZImpl : AevalPointCondition S σ) (hL : PointSubringCondition S σ law) {e : Fin (S.r + 1) → S.E}
    {finiteIndexInProof_14 : Fin (S.r + 1)} (he : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e) (he₀ : e finiteIndexInProof_14 = 1) (g : ℕ) {x : Fin (S.r + 1) → S.E}
    (hx : x ≠ 0) : ∃ κ, aeval x (mvPolynomialInProof_562 g finiteIndexInProof_14 law σ κ) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  by_cases hOneLeAlgebraMap : ∀ i, aeval x (σ i) = 0
  · obtain ⟨P, hP⟩ := hZImpl x hx hOneLeAlgebraMap
    have subringInProof_502 : P.subringInProof_3 σ := (LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hσ hP).2 hOneLeAlgebraMap
    obtain ⟨⟨j, l', hjl⟩, hs⟩ := hL P P x x subringInProof_502 subringInProof_502 hP hP
    have h0 := hs j l' hjl
    rw [sub_self] at h0
    obtain ⟨u, hu, maxInProof_112⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange he h0
    have hg : aeval x (wittVector_3 (law j finiteIndexInProof_14)) = u := by
      rw [aevalIdentity_128]
      have := congrFun maxInProof_112 finiteIndexInProof_14
      simpa [he₀] using this
    refine ⟨.inl (j, l), ?_⟩
    simp [mvPolynomialInProof_562, hg, hu, hl]
  · push Not at hOneLeAlgebraMap
    obtain ⟨i, hi⟩ := hOneLeAlgebraMap
    exact ⟨.inr (i, l), by simp [mvPolynomialInProof_562, hi, hl]⟩

private theorem aevalEqOne_10 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o b : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k} {N : ℕ}
    (ha : ∑ κ, a κ * mvPolynomialInProof_562 g o law σ κ = X b ^ N) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hxb : x b = 1) (hx : ∀ i, aeval x (σ i) = 0) :
    ∑ j, aeval x (expBound g o law a j) * aeval x (wittVector_3 (law j o)) ^ 2 = 1 := by
  have h := congrArg (aeval x) ha
  rw [map_pow, aeval_X, hxb, one_pow, map_sum, Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [mvPolynomialInProof_562, map_mul, map_pow, aeval_X, hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    expBound, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring

private theorem aevalIdentity_904 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) :
    ∑ l, aeval x (mvPolynomialInProof_660 g o law a i l) * D (x l) =
      ∑ j, aeval x (expBound g o law a j) * aevalMvPolynomial_3 (law j) o i x D := by
  simp only [mvPolynomialInProof_660, aevalMvPolynomial_3, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end MvPolynomialLawCondition_2

open MvPolynomial NumberField Module MvPolynomialLawCondition_2 in
theorem lawEquivFin : CorollariesLogCotangentCondition_32 := by
  intro G G' hJImpl evenIffTwoDvd S g m n σ law hΛ hσ hZImpl hL hg lawInProof_5 wittVectorLaw
  classical
  let ι₁ := Fin n × Fin (g + 1) × Fin (g + 1)
  let eq := Fintype.equivFin ι₁
  let ackMembershipLeCard : Fin (Fintype.card ι₁) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    fun J l => mvPolynomialInProof_321 (eq.symm J).2.1 (eq.symm J).2.2 (law (eq.symm J).1 l)
  have hL' : PointSubringCondition S σ ackMembershipLeCard := by
    have h := addGtMvPolynomial_2 S hσ hL wittVectorLaw
    intro P Q x y hP hQ hx hy
    obtain ⟨⟨J, l, hJImpl⟩, hs⟩ := h P Q x y hP hQ hx hy
    refine ⟨⟨eq J, l, by simpa [ackMembershipLeCard] using hJImpl⟩, fun J l hJImpl => ?_⟩
    exact hs (eq.symm J) l hJImpl
  have hbiImpl : ∀ J l, IsWeightedHomogeneousElimCondition (ackMembershipLeCard J l) (eq.symm J).2.1 (eq.symm J).2.2 :=
    fun J l => mvPolynomialInProof_581 _ _ _
  obtain ⟨finiteIndexInProof_14, e, heC, he⟩ := LogForms.Point.existsPointSmul S.homogeneous (0 : S.G.Point S.E)
  have he₀ : e finiteIndexInProof_14 = 1 := heC.2.1
  have coeffInProof_54 : ∀ J l, (ackMembershipLeCard J l).totalDegree ≤ g := fun J l => by
    refine le_trans ?_ (wittVectorLaw (eq.symm J).1 l)
    unfold totalDegree
    exact Finset.sup_mono (mvPolynomialSubsetSupport _ _ _)
  have hWittVectorIdentity_22 : ∀ J, (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)).totalDegree ≤ g := fun J => (wittVectorLeTotalDegree _).trans (coeffInProof_54 J finiteIndexInProof_14)
  let f := mvPolynomialInProof_562 g finiteIndexInProof_14 ackMembershipLeCard σ
  have hhom : ∀ κ, (f κ).IsHomogeneous (2 * g) :=
    lawIsHomogeneous (fun J => ⟨_, (hbiImpl J finiteIndexInProof_14).wittVectorIsHomogeneous⟩) hWittVectorIdentity_22 hσ lawInProof_5
  have hzeroImpl : ∀ y : Fin (S.r + 1) → AlgebraicClosure S.k, (∀ κ, aeval y (f κ) = 0) → y = 0 := by
    intro y hy
    let φ : AlgebraicClosure S.k →ₐ[S.k] S.E := (IsAlgClosure.equiv S.k (AlgebraicClosure S.k) S.E).toAlgHom
    by_contra hy0
    have hx : (fun l => φ (y l)) ≠ 0 := fun h =>
      hy0 (funext fun l => φ.injective (by simpa using congrFun h l))
    obtain ⟨κ, hκ⟩ := aevalNeZero_81 S hσ hZImpl hL' he he₀ g hx
    apply hκ
    have h := congrArg φ (hy κ)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
    exact h
  have hcard : Fintype.card (Fin (S.r + 1)) +
      Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) + 2 * g ≤ (g + 2) ^ 4 := by
    simp only [ι₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * (g + 1) * (g + 1) * (S.r + 1) ≤ (g + 1) * (g + 1) * (g + 1) * (g + 1) := by
      gcongr <;> omega
    have h2 : m * (S.r + 1) ≤ (g + 1) * (g + 1) := by gcongr <;> omega
    nlinarith [h1, h2]
  have hC := fun b => evenIffTwoDvd ((g + 2) ^ 4) (2 * g) S.k (Fin (S.r + 1)) _ f hcard hhom hzeroImpl b
  choose N a ha using hC
  refine ⟨fun i b l => mvPolynomialInProof_660 g finiteIndexInProof_14 ackMembershipLeCard (a b) i l, ⟨fun a' i => aeval e (S.ω.c a' finiteIndexInProof_14 i), ?_⟩, ?_⟩
  · intro L _ _ _ _ o x hEmptyIdentity hxo hOneLeAlgebraMap
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
    have hW : ∀ b (y : Fin (S.r + 1) → L), y b = 1 → (∀ i, aeval y (σ i) = 0) →
        ∑ J, aeval y (expBound g finiteIndexInProof_14 ackMembershipLeCard (a b) J) * aeval y (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)) ^ 2 = 1 :=
      fun b y hyb hAlgebraMapNeMapZero_2 => aevalEqOne_10 (ha b).1 hyb hAlgebraMapNeMapZero_2
    refine ⟨⟨hEmptyIdentity, hxo, aevalEqZero_69 S hσ hZImpl hx0 hOneLeAlgebraMap⟩, fun D => ⟨fun a' => ?_, fun i b hxb => ?_⟩⟩
    · rw [← mul_one (S.ω.value a' o x D), ← hW o x hxo hOneLeAlgebraMap, Finset.mul_sum]
      simp only [Algebra.smul_def, aevalIdentity_904]
      calc ∑ J, S.ω.value a' o x D * (aeval x (expBound g finiteIndexInProof_14 ackMembershipLeCard (a o) J) * aeval x (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)) ^ 2)
          = ∑ J, aeval x (expBound g finiteIndexInProof_14 ackMembershipLeCard (a o) J) * (aeval x (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)) ^ 2 * S.ω.value a' o x D) :=
            Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ J, aeval x (expBound g finiteIndexInProof_14 ackMembershipLeCard (a o) J) *
              ∑ i, algebraMap S.E L (aeval e (S.ω.c a' finiteIndexInProof_14 i)) * aevalMvPolynomial_3 (ackMembershipLeCard J) finiteIndexInProof_14 i x D := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [aevalEqAlgebraMap_30 S hΛ hσ hZImpl hL' he he₀ hxo hOneLeAlgebraMap D J a']
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    · set y : Fin (S.r + 1) → L := fun j => x j / x b with hy
      have hyb : y b = 1 := div_self hxb
      have hytImpl : y = (x b)⁻¹ • x := funext fun j => by
        show x j / x b = (x b)⁻¹ * x j
        rw [div_eq_inv_mul]
      have hAlgebraMapNeMapZero_2 : ∀ i, aeval y (σ i) = 0 := fun i => by
        obtain ⟨d, hd⟩ := hσ i
        rw [hytImpl, MvPolynomialLawCondition_2.aevalEqAlgebraMap_2 hd, hOneLeAlgebraMap i, mul_zero]
      rw [hΛ b]
      simp only [mvPolynomialDomain, Finset.notMem_empty, if_false]
      change _ = ∑ l, aeval y (mvPolynomialInProof_660 g finiteIndexInProof_14 ackMembershipLeCard (a b) i l) * D (y l)
      rw [aevalIdentity_904, aevalIdentity_904]
      set t := (x b)⁻¹
      let submoduleExpIdentity_5 : Fin (Fintype.card ι₁) → ℕ := fun J => ((eq.symm J).2.1 : ℕ) + (eq.symm J).2.2
      have hgy : ∀ J, aeval y (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)) = t ^ submoduleExpIdentity_5 J * aeval x (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)) := fun J => by
        rw [hytImpl]
        exact aevalIdentity_414 (hbiImpl J finiteIndexInProof_14) t x
      have hqyImpl : ∀ J, aevalMvPolynomial_3 (ackMembershipLeCard J) finiteIndexInProof_14 i y D = t ^ (2 * submoduleExpIdentity_5 J) * aevalMvPolynomial_3 (ackMembershipLeCard J) finiteIndexInProof_14 i x D := fun J => by
        rw [hytImpl]
        exact lamIdentity_53 (hbiImpl J) D finiteIndexInProof_14 i t x
      have hK := fun J J' => aevalIdentity_270 S hσ hZImpl hL' he he₀ hx0 hOneLeAlgebraMap D J J' i
      have hWx := hW o x hxo hOneLeAlgebraMap
      have hWyImpl := hW b y hyb hAlgebraMapNeMapZero_2
      calc ∑ J, aeval x (expBound g finiteIndexInProof_14 ackMembershipLeCard (a o) J) * aevalMvPolynomial_3 (ackMembershipLeCard J) finiteIndexInProof_14 i x D
          = (∑ J, aeval x (expBound g finiteIndexInProof_14 ackMembershipLeCard (a o) J) * aevalMvPolynomial_3 (ackMembershipLeCard J) finiteIndexInProof_14 i x D) *
              ∑ J', aeval y (expBound g finiteIndexInProof_14 ackMembershipLeCard (a b) J') * aeval y (wittVector_3 (ackMembershipLeCard J' finiteIndexInProof_14)) ^ 2 := by
            rw [hWyImpl, mul_one]
        _ = (∑ J, aeval x (expBound g finiteIndexInProof_14 ackMembershipLeCard (a o) J) * aeval x (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)) ^ 2) *
              ∑ J', aeval y (expBound g finiteIndexInProof_14 ackMembershipLeCard (a b) J') * aevalMvPolynomial_3 (ackMembershipLeCard J') finiteIndexInProof_14 i y D := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
            rw [hgy J', hqyImpl J']
            linear_combination (aeval x (expBound g finiteIndexInProof_14 ackMembershipLeCard (a o) J) * aeval y (expBound g finiteIndexInProof_14 ackMembershipLeCard (a b) J') *
              t ^ (2 * submoduleExpIdentity_5 J')) * hK J J'
        _ = _ := by rw [hWx, one_mul]
  · intro i b l
    have algebraMapInProof_146 : 0 ≤ ∑ i, coeffHeight (σ i) := Finset.sum_nonneg fun i _ => coeffHeightNonneg _
    have hAlgebraMapNeZero : 0 ≤ ∑ j, ∑ l, coeffHeight (law j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => coeffHeightNonneg _
    have hw0 : (0 : ℝ) ≤ finrank ℚ S.k := Nat.cast_nonneg _
    obtain ⟨s, hs_defImpl⟩ : ∃ s : ℝ, s = ∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) + finrank ℚ S.k :=
      ⟨_, rfl⟩
    rw [← hs_defImpl]
    have hs : (finrank ℚ S.k : ℝ) ≤ s := by linarith
    have hs0 : 0 ≤ s := hw0.trans hs
    have hCoeffHeightIdentity_2 : ∀ j l, coeffHeight (law j l) ≤ (1 : ℕ) * s := fun j l => by
      have h1 : coeffHeight (law j l) ≤ ∑ l, coeffHeight (law j l) :=
        Finset.single_le_sum (fun l _ => coeffHeightNonneg _) (Finset.mem_univ l)
      have h2 : ∑ l, coeffHeight (law j l) ≤ ∑ j, ∑ l, coeffHeight (law j l) :=
        Finset.single_le_sum (f := fun j => ∑ l, coeffHeight (law j l))
          (fun j _ => Finset.sum_nonneg fun l _ => coeffHeightNonneg _) (Finset.mem_univ j)
      push_cast
      linarith
    have hEqInvOfMulEqOneLeftIdentity : ∀ i, coeffHeight (σ i) ≤ (1 : ℕ) * s := fun i => by
      have h1 : coeffHeight (σ i) ≤ ∑ i, coeffHeight (σ i) :=
        Finset.single_le_sum (fun i _ => coeffHeightNonneg _) (Finset.mem_univ i)
      push_cast
      linarith
    obtain ⟨C0, hC0Impl⟩ : ∃ C0, C0 = g + 1 + (g + 1) ^ (S.r + 1 + (S.r + 1)) := ⟨_, rfl⟩
    have hAevalIdentity_93 : ∀ j l, TotalDegreeSupportCondition C0 s (law j l) := fun j l => by
      have := cardInProof_93 (wittVectorLaw j l) (hCoeffHeightIdentity_2 j l) hs0
      simpa [hC0Impl, Fintype.card_sum, Fintype.card_fin] using this
    have ballInProof_13 : ∀ i, TotalDegreeSupportCondition C0 s (σ i) := fun i => by
      refine (cardInProof_93 (lawInProof_5 i) (hEqInvOfMulEqOneLeftIdentity i) hs0).mono ?_ hs0
      simp only [hC0Impl, Fintype.card_fin]
      have : (g + 1) ^ (S.r + 1) ≤ (g + 1) ^ (S.r + 1 + (S.r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hMvPolynomialIdentity_136 : ∀ J l, TotalDegreeSupportCondition C0 s (ackMembershipLeCard J l) := fun J l => (hAevalIdentity_93 _ _).mvPolynomialInProof_321 _ _
    obtain ⟨C1, hcomapImpl⟩ : ∃ C1, C1 = ((C0 + 1) ^ 2 + 1) ^ 2 := ⟨_, rfl⟩
    have hPowEqHcomap : (C0 + 1) ^ 2 ≤ C1 := by rw [hcomapImpl]; nlinarith
    have hLeTransIdentity_160 : C0 ≤ C1 := le_trans (by nlinarith) hPowEqHcomap
    have hdSImpl : ∀ J, TotalDegreeSupportCondition C1 s (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)) := fun J => ((hMvPolynomialIdentity_136 J finiteIndexInProof_14).wittVector_3 hs).mono hPowEqHcomap hs0
    have hpS : ∀ J i l, TotalDegreeSupportCondition C1 s (wittVector_3 (pderiv (Sum.inl l) (ackMembershipLeCard J i))) := fun J i l => by
      have := (((hMvPolynomialIdentity_136 J i).evalGt_2 hs (Sum.inl l)).wittVector_3 hs)
      rw [hcomapImpl]
      exact this.mono (by nlinarith) hs0
    have hdS' : ∀ J i, TotalDegreeSupportCondition C1 s (wittVector_3 (ackMembershipLeCard J i)) := fun J i => ((hMvPolynomialIdentity_136 J i).wittVector_3 hs).mono hPowEqHcomap hs0
    obtain ⟨C2Impl, submoduleMatrix_8⟩ : ∃ C2Impl, C2Impl = (C1 + C1 + 1) ^ 4 := ⟨_, rfl⟩
    have hPowEqMulNonneg_2 : C1 ≤ C2Impl := by
      rw [submoduleMatrix_8]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨fEqFinrank, hC3⟩ : ∃ fEqFinrank, fEqFinrank = 2 * (C2Impl + C2Impl) := ⟨_, rfl⟩
    have hqS : ∀ J i l, TotalDegreeSupportCondition fEqFinrank s (mvPolynomialInProof_319 (ackMembershipLeCard J) finiteIndexInProof_14 i l) := fun J i l => by
      have := ((hpS J i l).mul hs (hdSImpl J)).intermediateFieldGt hs ((hdS' J i).mul hs (hpS J finiteIndexInProof_14 l))
      rw [hC3, submoduleMatrix_8]
      exact this
    obtain ⟨logHeightDistinct, submoduleMatrix_21⟩ : ∃ logHeightDistinct, logHeightDistinct = C2Impl + 2 * g := ⟨_, rfl⟩
    have hfSImpl : ∀ κ, TotalDegreeSupportCondition logHeightDistinct s (f κ) := by
      rintro (⟨J, b'⟩ | ⟨i', l'⟩)
      · have h := ((hdSImpl J).mul hs (hdSImpl J)).succPowSucc_4 b' (2 * g - 2 * (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)).totalDegree) hs0
        rw [← pow_two, mul_comm (X b' ^ _) _, ← submoduleMatrix_8] at h
        exact h.mono (C' := logHeightDistinct) (by rw [submoduleMatrix_21]; omega) hs0
      · have h := (ballInProof_13 i').succPowSucc_4 l' (2 * g - (σ i').totalDegree) hs0
        rw [mul_comm (X l' ^ _) _] at h
        exact h.mono (C' := logHeightDistinct) (by rw [submoduleMatrix_21]; have := hLeTransIdentity_160.trans hPowEqMulNonneg_2; omega) hs0
    obtain ⟨K, hK⟩ : ∃ K,
        K = Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) := ⟨_, rfl⟩
    have hSummableIdentity_4 : ∑ κ, coeffHeight (f κ) + finrank ℚ S.k ≤ ((K * logHeightDistinct + 1 : ℕ) : ℝ) * s := by
      have h1 : ∑ κ, coeffHeight (f κ) ≤
          ∑ _κ : (Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1)), (logHeightDistinct : ℝ) * s :=
        Finset.sum_le_sum fun κ _ => (hfSImpl κ).2.2
      rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul] at h1
      have h2 : ((K * logHeightDistinct + 1 : ℕ) : ℝ) * s = (K : ℝ) * ((logHeightDistinct : ℝ) * s) + s := by push_cast; ring
      rw [h2]
      linarith
    obtain ⟨D0Impl, hD0⟩ : ∃ D0Impl, D0Impl = G ((g + 2) ^ 4) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = D0Impl * (K * logHeightDistinct + 1) := ⟨_, rfl⟩
    obtain ⟨matrixLeSubmodule, submoduleMatrix_28⟩ : ∃ matrixLeSubmodule, matrixLeSubmodule = D0Impl + H + (D0Impl + 1) ^ (S.r + 1) := ⟨_, rfl⟩
    have haS : ∀ b κ, TotalDegreeSupportCondition matrixLeSubmodule s (a b κ) := fun b κ => by
      obtain ⟨hd, hh⟩ := (ha b).2 κ
      have hh' : coeffHeight (a b κ) ≤ (H : ℝ) * s := by
        calc coeffHeight (a b κ) ≤ G ((g + 2) ^ 4) * (∑ κ, coeffHeight (f κ) + finrank ℚ S.k) := hh
          _ ≤ G ((g + 2) ^ 4) * (((K * logHeightDistinct + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left hSummableIdentity_4 (Nat.cast_nonneg _)
          _ = (H : ℝ) * s := by rw [hH, hD0]; push_cast; ring
      have := cardInProof_93 (hd.trans hD0.symm.le) hh' hs0
      rw [submoduleMatrix_28]
      simpa [Fintype.card_fin] using this
    obtain ⟨evalNeEvalEval, toAffineInProof_5⟩ : ∃ evalNeEvalEval, evalNeEvalEval = 2 * (S.r + 1 + 1) ^ 2 * (matrixLeSubmodule + 2 * g) := ⟨_, rfl⟩
    have hwS : ∀ b J, TotalDegreeSupportCondition evalNeEvalEval s (expBound g finiteIndexInProof_14 ackMembershipLeCard (a b) J) := fun b J => by
      have := TotalDegreeSupportCondition.mprInProof hs Finset.univ
        (f := fun b' => a b (.inl (J, b')) * X b' ^ (2 * g - 2 * (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)).totalDegree)) (C := matrixLeSubmodule + 2 * g)
        fun b' _ => by
          have h := (haS b (.inl (J, b'))).succPowSucc_4 b' (2 * g - 2 * (wittVector_3 (ackMembershipLeCard J finiteIndexInProof_14)).totalDegree) hs0
          rw [mul_comm (X b' ^ _) _] at h
          exact h.mono (C' := matrixLeSubmodule + 2 * g) (by omega) hs0
      rw [Finset.card_univ, Fintype.card_fin, ← toAffineInProof_5] at this
      exact this
    obtain ⟨xMemCard, hHcomm⟩ : ∃ xMemCard, xMemCard = (evalNeEvalEval + fEqFinrank + 1) ^ 4 := ⟨_, rfl⟩
    obtain ⟨derivativeEqSubmodule, hMaxEqLeMaxRight_3⟩ : ∃ derivativeEqSubmodule, derivativeEqSubmodule = 2 * (Fintype.card ι₁ + 1) ^ 2 * xMemCard := ⟨_, rfl⟩
    have triMapIntCastEq : TotalDegreeSupportCondition derivativeEqSubmodule s (mvPolynomialInProof_660 g finiteIndexInProof_14 ackMembershipLeCard (a b) i l) := by
      have := TotalDegreeSupportCondition.mprInProof hs Finset.univ
        (f := fun J => expBound g finiteIndexInProof_14 ackMembershipLeCard (a b) J * mvPolynomialInProof_319 (ackMembershipLeCard J) finiteIndexInProof_14 i l) (C := xMemCard) fun J _ => by
          rw [hHcomm]
          exact (hwS b J).mul hs (hqS J i l)
      rw [Finset.card_univ, Fintype.card_fin, ← hMaxEqLeMaxRight_3] at this
      exact this
    have hbound : derivativeEqSubmodule ≤ G' g := by
      have hG := hJImpl.1
      have l2Impl : ∀ {x}, x ≤ g → x ≤ G^[2] g := fun hx => hx.trans (hG.bLePow 2 g)
      have c2 : ∀ {x}, x ≤ 1000 → x ≤ G^[2] g := fun hx => hx.trans (hG.powBoundInProof_7 g)
      have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
      have c : ∀ {x} j, x ≤ 1000 → 2 ≤ j → x ≤ G^[j] g := fun j hx hj => up (c2 hx) hj
      have e1 : g + 1 ≤ G^[3] g := hG.add_memInProof (l2Impl le_rfl) (c2 (by norm_num))
      have erImpl : S.r + 1 ≤ G^[3] g := hG.add_memInProof (l2Impl (by omega)) (c2 (by norm_num))
      have e2 : S.r + 1 + (S.r + 1) ≤ G^[4] g := hG.add_memInProof erImpl erImpl
      have e3Impl : (g + 1) ^ (S.r + 1 + (S.r + 1)) ≤ G^[5] g := hG.derivIdealSheafIterate_pow_le (up e1 (by norm_num)) e2
      have e4 : C0 ≤ G^[6] g := by
        rw [hC0Impl]
        exact hG.add_memInProof (up e1 (by norm_num)) e3Impl
      have e5 : C1 ≤ G^[10] g := by
        rw [hcomapImpl]
        have a1 : C0 + 1 ≤ G^[7] g := hG.add_memInProof e4 (c 6 (by norm_num) (by norm_num))
        have a2 : (C0 + 1) ^ 2 ≤ G^[8] g := hG.derivIdealSheafIterate_pow_le a1 (c 7 (by norm_num) (by norm_num))
        have a3 : (C0 + 1) ^ 2 + 1 ≤ G^[9] g := hG.add_memInProof a2 (c 8 (by norm_num) (by norm_num))
        exact hG.derivIdealSheafIterate_pow_le a3 (c 9 (by norm_num) (by norm_num))
      have e6 : C2Impl ≤ G^[13] g := by
        rw [submoduleMatrix_8]
        have a1 : C1 + C1 ≤ G^[11] g := hG.add_memInProof e5 e5
        have a2 : C1 + C1 + 1 ≤ G^[12] g := hG.add_memInProof a1 (c 11 (by norm_num) (by norm_num))
        exact hG.derivIdealSheafIterate_pow_le a2 (c 12 (by norm_num) (by norm_num))
      have e7Impl : fEqFinrank ≤ G^[15] g := by
        rw [hC3]
        exact hG.mulLeMax (c 14 (by norm_num) (by norm_num)) (hG.add_memInProof e6 e6)
      have eg : 2 * g ≤ G^[3] g := hG.mulLeMax (c2 (by norm_num)) (l2Impl le_rfl)
      have e8 : logHeightDistinct ≤ G^[14] g := by
        rw [submoduleMatrix_21]
        exact hG.add_memInProof e6 (up eg (by norm_num))
      have ePImpl : (g + 2) ^ 4 ≤ G^[4] g :=
        hG.derivIdealSheafIterate_pow_le (hG.add_memInProof (l2Impl le_rfl) (c2 (by norm_num))) (c 3 (by norm_num) (by norm_num))
      have hKP : K ≤ (g + 2) ^ 4 := by
        have h := hcard
        rw [← hK] at h
        exact le_trans (Nat.le_add_left K _) (le_trans (Nat.le_add_right _ (2 * g)) h)
      have intermediateFieldIndepConditionMap : K ≤ G^[4] g := hKP.trans ePImpl
      have subNeZero : D0Impl ≤ G^[5] g := by
        rw [hD0]
        exact hG.powBoundInProof_4 ePImpl
      have e11 : H ≤ G^[17] g := by
        rw [hH]
        have a1 : K * logHeightDistinct ≤ G^[15] g := hG.mulLeMax (up intermediateFieldIndepConditionMap (by norm_num)) e8
        have a2 : K * logHeightDistinct + 1 ≤ G^[16] g := hG.add_memInProof a1 (c 15 (by norm_num) (by norm_num))
        exact hG.mulLeMax (up subNeZero (by norm_num)) a2
      have e12Impl : matrixLeSubmodule ≤ G^[19] g := by
        rw [submoduleMatrix_28]
        have a1 : D0Impl + H ≤ G^[18] g := hG.add_memInProof (up subNeZero (by norm_num)) e11
        have a2 : D0Impl + 1 ≤ G^[6] g := hG.add_memInProof subNeZero (c 5 (by norm_num) (by norm_num))
        have a3 : (D0Impl + 1) ^ (S.r + 1) ≤ G^[7] g := hG.derivIdealSheafIterate_pow_le a2 (up erImpl (by norm_num))
        exact hG.add_memInProof a1 (up a3 (by norm_num))
      have hAddEqValuation : evalNeEvalEval ≤ G^[21] g := by
        rw [toAffineInProof_5]
        have a1 : matrixLeSubmodule + 2 * g ≤ G^[20] g := hG.add_memInProof e12Impl (up eg (by norm_num))
        have a2 : S.r + 1 + 1 ≤ G^[4] g := hG.add_memInProof erImpl (c 3 (by norm_num) (by norm_num))
        have a3 : (S.r + 1 + 1) ^ 2 ≤ G^[5] g := hG.derivIdealSheafIterate_pow_le a2 (c 4 (by norm_num) (by norm_num))
        have a4Impl : 2 * (S.r + 1 + 1) ^ 2 ≤ G^[6] g := hG.mulLeMax (c 5 (by norm_num) (by norm_num)) a3
        exact hG.mulLeMax (up a4Impl (by norm_num)) a1
      have hPowEqPowLePowRight_27 : xMemCard ≤ G^[24] g := by
        rw [hHcomm]
        have a1 : evalNeEvalEval + fEqFinrank ≤ G^[22] g := hG.add_memInProof hAddEqValuation (up e7Impl (by norm_num))
        have a2 : evalNeEvalEval + fEqFinrank + 1 ≤ G^[23] g := hG.add_memInProof a1 (c 22 (by norm_num) (by norm_num))
        exact hG.derivIdealSheafIterate_pow_le a2 (c 23 (by norm_num) (by norm_num))
      have extInProof_15 : Fintype.card ι₁ ≤ K := by
        rw [hK]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
      have hExpIdentity_20 : derivativeEqSubmodule ≤ G^[25] g := by
        rw [hMaxEqLeMaxRight_3]
        have a1 : Fintype.card ι₁ + 1 ≤ G^[5] g := hG.add_memInProof (extInProof_15.trans intermediateFieldIndepConditionMap) (c 4 (by norm_num) (by norm_num))
        have a2 : (Fintype.card ι₁ + 1) ^ 2 ≤ G^[6] g := hG.derivIdealSheafIterate_pow_le a1 (c 5 (by norm_num) (by norm_num))
        have a3 : 2 * (Fintype.card ι₁ + 1) ^ 2 ≤ G^[7] g := hG.mulLeMax (c 6 (by norm_num) (by norm_num)) a2
        exact hG.mulLeMax (up a3 (by norm_num)) hPowEqPowLePowRight_27
      exact hJImpl.lift.le hExpIdentity_20 (by norm_num)
    exact ⟨triMapIntCastEq.1.trans hbound, triMapIntCastEq.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) hs0)⟩

end Corollaries.LogCotangent
