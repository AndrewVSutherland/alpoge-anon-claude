module
public import P.BombieriLangHeights.ExplicitHeights.MatrixDetDistinct2

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives

section Helpers
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem valueEqZero_890 : z.val 0 = 0 := by
  simp only [PointImpl.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

private theorem mulIdentity_1573 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  simp only [PointImpl.val, z.A.mul_mem ha hc, ha, hc, dite_true]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem powIdentity_626 {a : K} (ha : a ∈ z.A) (e : ℕ) : z.val (a ^ e) = z.val a ^ e := by
  simp only [PointImpl.val, z.A.pow_mem ha e, ha, dite_true]
  exact map_pow z.φ ⟨a, ha⟩ e

end Helpers
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem matrixDetDistinct_5 (hG : ValuationCondition G) (hNormLeT_2 : HeightTransferImpl.FamValuationSubringCondition G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : EqnCondition_2 P m k u f) (heightLeFinrank : SizedImpl P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : PointImpl P.K F) (hz : AlgOfSizeCondition (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ PairForm.AevalDegCondition P (fun b => z.val (P.x b)) w) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.matrixDet (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧ (∀ l, w (z.val (u (I l))) = 1) ∧
      ∀ i, w (z.val (f i)) ≤ w (z.val (P.x b)) ^ k * w (z.val (P.matrixDet (u ∘ I))) ^ m := by
  classical
  have hA : ∀ c, AlgOfSize g₁ (P.x ∘ T) c → c ∈ z.A := fun c hc => cMembership z hG hz hc
  obtain ⟨b, -, hb'⟩ :=
    Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b)) := fun b' => hb' b' (Finset.mem_univ _)
  obtain ⟨j, hj0, hj1⟩ := aevalDistinct_14 hG heightLeFinrank z hz w hD b hb
  let U : Set (Fin t) := {l | w (z.val (u l)) = 1}
  obtain ⟨I₀, hJac_3, hJac⟩ := matrixDetDistinct_4 hG hNormLeT_2 hind hF heightLeFinrank z hz w hN hD
  obtain ⟨I, hIS, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Fin P.n → Fin t => (∀ l, I l ∈ U) ∧ P.matrixDet (u ∘ I) ≠ 0)
    (fun I => w (z.val (P.matrixDet (u ∘ I)))) ⟨I₀, by simpa [U, hJac_3] using hJac⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIS hIsMaximalEqIdeal_2
  obtain ⟨hIspan, hI0⟩ := hIS
  refine ⟨b, I, hI0, hb, hIspan, fun i => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, valueEqZero_890, map_zero]
    positivity
  obtain ⟨hCoordXNe, hTranscendentalDistinct_3⟩ := cMembershipNe z hG hz (heightLeFinrank.coord b).1 (heightLeFinrank.coord b).2 (P.x_ne b)
  obtain ⟨hJi, hJ0Impl⟩ := cMembershipNe z hG hz (heightLeFinrank.jac I I).1 (heightLeFinrank.jac I I).2.1 hI0
  have hFinitePlaceIdentity_13 : 0 < w (z.val (P.x b)) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 hTranscendentalDistinct_3).symm
  have hwJ : 0 < w (z.val (P.matrixDet (u ∘ I))) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 hJ0Impl).symm
  let α := Fin (P.M + 1) ⊕ Unit ⊕ {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U}
  let a : α → P.K := Sum.elim (fun i' => P.x i' / P.x b) (Sum.elim
    (fun _ => (aeval (fun i' => P.x i' / P.x b) (P.g j))⁻¹)
    fun I' => P.matrixDet (u ∘ I'.1) / P.matrixDet (u ∘ I))
  let c : Option {l : Fin t // l ∉ U} → P.K := fun o => o.elim
    (P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i)
    fun l => if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹
  have hcard := heightLeFinrank.card
  have hτ : Fintype.card (indepInProof_9 P T hind).τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hα : Fintype.card α ≤ g₁ := by
    have h2 : Fintype.card {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U} ≤ t ^ P.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [α, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hβ : Fintype.card (Option {l : Fin t // l ∉ U}) ≤ g₁ := by
    have h1 : Fintype.card {l : Fin t // l ∉ U} ≤ t :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin t).le
    rw [Fintype.card_option]
    omega
  have hsa : ∀ l, AlgOfSize g₁ (P.x ∘ T) (a l) := by
    rintro (i' | _ | I')
    · exact heightLeFinrank.ratio i' b
    · exact (heightLeFinrank.form j b).2
    · exact (heightLeFinrank.jac I I'.1).2.2
  have hscImpl : ∀ o, AlgOfSize g₁ (P.x ∘ T) (c o) := by
    rintro (_ | l)
    · exact heightLeFinrank.quot I b i
    · simp only [c, Option.elim]
      split_ifs
      · exact (heightLeFinrank.unit l.1).1
      · exact (heightLeFinrank.unit l.1).2
  have ha1Impl : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | _ | I')
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, mulIdentity_1573 z (hA _ (heightLeFinrank.coord i').1) (hA _ (heightLeFinrank.coord b).2), hCoordXNe,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hb i') hFinitePlaceIdentity_13.le
    · exact hj1
    · change w (z.val (P.matrixDet (u ∘ I'.1) / P.matrixDet (u ∘ I))) ≤ 1
      by_cases h0 : P.matrixDet (u ∘ I'.1) = 0
      · rw [h0, zero_div, valueEqZero_890, map_zero]
        exact zero_le_one
      rw [div_eq_mul_inv, mulIdentity_1573 z (hA _ (heightLeFinrank.jac I'.1 I).1) (hA _ (heightLeFinrank.jac I I).2.1), hJi,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hIsMaximalEqIdeal_2 I'.1 ⟨I'.2, h0⟩) hwJ.le
  have hvalImpl : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ l, algebraMap P.K _ (a l) ∈ O) →
      ∃ o, 1 ≤ O.valuation (algebraMap P.K _ (c o)) := by
    intro O hQ ha
    let valuationSubringRatFunc_4 := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hm : ∀ y, y ∈ valuationSubringRatFunc_4 ↔ algebraMap P.K _ y ∈ O := fun y => ValuationSubring.mem_comap
    have inrInProof_38 : ∀ q : ℚ, (q : P.K) ∈ valuationSubringRatFunc_4 := fun q => (hm _).2 (by rw [map_ratCast]; exact hQ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ valuationSubringRatFunc_4 := fun i' => (hm _).2 (ha (Sum.inl i'))
    have hMulLeAdd := (hm _).2 (ha (Sum.inr (Sum.inl ())))
    have hI₀ : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.matrixDet (u ∘ I') ≠ 0 →
        P.matrixDet (u ∘ I') / P.matrixDet (u ∘ I) ∈ valuationSubringRatFunc_4 := fun I' h _ =>
      (hm _).2 (ha (Sum.inr (Sum.inr ⟨I', h⟩)))
    rcases matrixDetDistinct_2 hF valuationSubringRatFunc_4 inrInProof_38 b hb₀ j hj0 hMulLeAdd U I hI0 hI₀ i with
      h | ⟨l, hLLeU, hAlgebraMapNeZero, hl1Impl, hl2Impl⟩
    · refine ⟨none, oneLeValuation_2 O ((map_ne_zero _).2 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi)) ?_⟩
      change (algebraMap P.K _ (P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact (hm _).1 h
    · refine ⟨some ⟨l, hLLeU⟩, ?_⟩
      change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
      split_ifs
      · refine (valuationEqOne_44 O ((map_ne_zero _).2 hAlgebraMapNeZero) ((hm _).1 hl1Impl) ?_).ge
        rw [← map_inv₀]
        exact (hm _).1 hl2Impl
      · refine (valuationEqOne_44 O ((map_ne_zero _).2 (inv_ne_zero hAlgebraMapNeZero))
          ((hm _).1 hl2Impl) ?_).ge
        rw [← map_inv₀, inv_inv]
        exact (hm _).1 hl1Impl
  obtain ⟨N', hJac_2, hValueNonneg_61, o, ho⟩ :=
    hNormLeT_2 (indepInProof_9 P T hind) g₁ _ _ a c ⟨hτ, hα, hsa⟩ ⟨hτ, hβ, hscImpl⟩ hvalImpl F z w.1 hz ha1Impl
  rw [oneIdentity_107, one_mul] at ho
  have h1 : 1 ≤ w (z.val (c o)) := (hN N' hValueNonneg_61 hJac_2).symm.le.trans ho
  rcases o with _ | l
  ·
    have hc : f i * (P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i) =
        P.x b ^ k * P.matrixDet (u ∘ I) ^ m := by
      field_simp
    have hxA := hA _ (heightLeFinrank.coord b).1
    have hJA := hA _ (heightLeFinrank.jac I I).1
    have hvImpl := congrArg (fun y => w (z.val y)) hc
    rw [mulIdentity_1573 z (hA _ (heightLeFinrank.sec i).1) (hA _ (heightLeFinrank.quot I b i)),
      mulIdentity_1573 z (z.A.pow_mem hxA k) (z.A.pow_mem hJA m), powIdentity_626 z hxA, powIdentity_626 z hJA,
      map_mul, map_mul, map_pow, map_pow] at hvImpl
    rw [← hvImpl]
    exact le_mul_of_one_le_right (by positivity) h1
  · exfalso
    have hl : w (z.val (u l.1)) ≠ 1 := l.2
    change 1 ≤ w (z.val (if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹)) at h1
    split_ifs at h1 with hlt
    · linarith
    · have hgt : 1 < w (z.val (u l.1)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
      have hAlgebraMapNeZero : u l.1 ≠ 0 := by
        intro h0
        rw [h0, valueEqZero_890, map_zero] at hgt
        linarith
      rw [(cMembershipNe z hG hz (heightLeFinrank.unit l.1).1 (heightLeFinrank.unit l.1).2 hAlgebraMapNeZero).1, map_inv₀] at h1
      linarith [inv_lt_one_of_one_lt₀ hgt]

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
