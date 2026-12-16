import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode

noncomputable section
namespace Arithmetic.EffectiveFormImpl.MaxLeAddOfNonnegEqZeroTheory
open FunctionFieldCurves SearchHeights V.SchemeSetting
open scoped NNReal Classical IntermediateField

section
variable {Ω : Type} [Field Ω]

def absoluteValueInProof_4 (b : Valuation Ω ℝ≥0) : AbsoluteValue Ω ℝ where
  toFun a := (b a : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := (b x).2
  eq_zero' x := by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    have h' : (b (x + y) : ℝ) ≤ max (b x : ℝ) (b y) := by exact_mod_cast b.map_add x y
    exact h'.trans (max_le_add_of_nonneg (b x).2 (b y).2)

theorem absoluteValueIdentity_2 (b : Valuation Ω ℝ≥0) (a : Ω) : absoluteValueInProof_4 b a = (b a : ℝ) := rfl

theorem isNonarchimedeanAbsoluteValue_7 (b : Valuation Ω ℝ≥0) : IsNonarchimedean (absoluteValueInProof_4 b) := fun x y => by
  rw [absoluteValueIdentity_2, absoluteValueIdentity_2, absoluteValueIdentity_2]
  exact_mod_cast b.map_add x y

theorem factorizationStrictBound (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def arithmeticEffectiveForm_14 : GenElimCondition L t := ⟨⊥, inferInstance⟩

theorem algebraMapLeOne_8 (b : FieldPointAbsoluteValueStrictData L t) (c : L) : (b.1 (algebraMap L Ω c) : ℝ) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; simp
  · rw [b.2.1 c hc]; simp

variable (ExpSpanBoundCondition : BothOffVData L t)
include ExpSpanBoundCondition

theorem addEqZero_3 {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) (hψ : SubmoduleColIdentityCondition ψ) :
    eNNRealLeBall (fun b => φ b + ψ b) = eNNRealLeBall φ + eNNRealLeBall ψ := ExpSpanBoundCondition.vInProof.add φ ψ hφ hψ

theorem mulIdentity_2 (c : ℝ) {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) : eNNRealLeBall (fun b => c * φ b) = c * eNNRealLeBall φ :=
  ExpSpanBoundCondition.vInProof.smul c φ hφ

theorem cardBound_15 {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) (hψ : SubmoduleColIdentityCondition ψ) (h : ∀ b, φ b ≤ ψ b) :
    eNNRealLeBall φ ≤ eNNRealLeBall ψ := by
  have hn : SubmoduleColIdentityCondition fun b => (-1 : ℝ) * φ b := ExpSpanBoundCondition.map₂ (fun u _ => (-1) * u) φ φ (by norm_num) hφ hφ
  have hs : SubmoduleColIdentityCondition fun b => ψ b + (-1 : ℝ) * φ b :=
    ExpSpanBoundCondition.map₂ (fun u v => u + v) ψ (fun b => (-1 : ℝ) * φ b) (by norm_num) hψ hn
  have h1 : 0 ≤ eNNRealLeBall fun b => ψ b + (-1 : ℝ) * φ b :=
    ExpSpanBoundCondition.vInProof.nonneg _ hs fun b => by
      have := h b
      show (0 : ℝ) ≤ ψ b + (-1) * φ b
      linarith
  rw [addEqZero_3 ExpSpanBoundCondition hψ hn, mulIdentity_2 ExpSpanBoundCondition (-1) hφ] at h1
  linarith

theorem valuePos_270 {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (hs : SubmoduleColIdentityCondition φ) (h0 : ∀ b, 0 ≤ φ b) (b0Impl : FieldPointAbsoluteValueStrictData L t) (hb0Impl : 0 < φ b0Impl) :
    0 < eNNRealLeBall φ := by
  obtain ⟨⟨N, hN⟩, halImpl⟩ := hs
  obtain ⟨hu, -, -⟩ := ExpSpanBoundCondition.valuationIdentity_2 N b0Impl
  have hind : SubmoduleColIdentityCondition fun b => if FieldPointAbsoluteValueStrictData.ReadCondition N b0Impl b then b0Impl.mvPolynomialIdentity N else 0 := by
    refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
    · have : FieldPointAbsoluteValueStrictData.ReadCondition N b0Impl b ↔ FieldPointAbsoluteValueStrictData.ReadCondition N b0Impl b' :=
        ⟨fun h1 a ha => (h1 a ha).trans (h a ha), fun h1 a ha => (h1 a ha).trans (h a ha).symm⟩
      simp only [this]
    · obtain ⟨c, hc, hc'⟩ := ExpSpanBoundCondition.off N b0Impl
      exact ⟨c, hc, fun b hb => if_neg (hc' b hb)⟩
  have hOverBound := ExpSpanBoundCondition.vInProof.place N b0Impl
  have hfin : (0 : ℝ) < Module.finrank L⟮t⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hc : 0 < φ b0Impl / b0Impl.mvPolynomialIdentity N := div_pos hb0Impl hu
  have hle : ∀ b, φ b0Impl / b0Impl.mvPolynomialIdentity N * (if FieldPointAbsoluteValueStrictData.ReadCondition N b0Impl b then b0Impl.mvPolynomialIdentity N else 0) ≤ φ b := by
    intro b
    split_ifs with h
    · rw [← hN b0Impl b h, div_mul_cancel₀ _ hu.ne']
    · rw [mul_zero]; exact h0 b
  have hsmImpl : SubmoduleColIdentityCondition fun b => φ b0Impl / b0Impl.mvPolynomialIdentity N * (if FieldPointAbsoluteValueStrictData.ReadCondition N b0Impl b then b0Impl.mvPolynomialIdentity N else 0) :=
    ExpSpanBoundCondition.map₂ (fun u _ => φ b0Impl / b0Impl.mvPolynomialIdentity N * u) _ _ (by simp) hind hind
  have hm := cardBound_15 ExpSpanBoundCondition hsmImpl ⟨⟨N, hN⟩, halImpl⟩ hle
  rw [mulIdentity_2 ExpSpanBoundCondition _ hind, hOverBound] at hm
  have : 0 < φ b0Impl / b0Impl.mvPolynomialIdentity N * (1 / (Module.finrank L⟮t⟯ N.1 : ℝ)) := mul_pos hc (by positivity)
  linarith

theorem logGt_15 {r : ℕ} (a : Fin r → Ω) (ha : ∃ i, a i ≠ 0) :
    SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => Real.log (⨆ i, (b.1 (a i) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨N', -, hN', -⟩ := ExpSpanBoundCondition.level arithmeticEffectiveForm_14 (Finset.univ.image a)
    refine ⟨N', fun b b' h => ?_⟩
    have : ∀ i, (b.1 (a i) : ℝ) = b'.1 (a i) := fun i => by
      rw [h (a i) (hN' _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))]
    simp only [this]
  · have hallImpl : ∀ s : Finset (Fin r),
        CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ i ∈ s, a i ≠ 0 → b.1 (a i) = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_ne_zero, fun _ _ i hi => absurd hi (by simp)⟩
      | insert j s hj ih =>
        have hj' : CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => a j ≠ 0 → b.1 (a j) = 1 := by
          by_cases h : a j = 0
          · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
          · exact ⟨a j, h, fun b hb _ => hb⟩
        obtain ⟨c, hc, hc'⟩ := ExpSpanBoundCondition.both _ _ ih hj'
        exact ⟨c, hc, fun b hb i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact (hc' b hb).2
          · exact (hc' b hb).1 i hi⟩
    obtain ⟨c, hc, hc'⟩ := hallImpl Finset.univ
    refine ⟨c, hc, fun b hb => ?_⟩
    have h1 : ∀ i, (b.1 (a i) : ℝ) ≤ 1 := fun i => by
      by_cases h : a i = 0
      · rw [h, map_zero]; simp
      · rw [hc' b hb i (Finset.mem_univ i) h]; simp
    obtain ⟨i0, hi0Impl⟩ := ha
    haveI : Nonempty (Fin r) := ⟨i0⟩
    have : (⨆ i, (b.1 (a i) : ℝ)) = 1 := by
      refine le_antisymm (ciSup_le h1) ?_
      have := le_ciSup (Set.finite_range fun i => (b.1 (a i) : ℝ)).bddAbove i0
      rw [hc' b hb i0 (Finset.mem_univ _) hi0Impl] at this
      simpa using this
    show Real.log (⨆ i, (b.1 (a i) : ℝ)) = 0
    rw [this, Real.log_one]

theorem oneStrictBound_112 (IsDomainHenselianLocalRingCondition : CardInjectiveSupportMonomialPrimes) (hB : ElimInrCondition L t) : ∃ b : FieldPointAbsoluteValueStrictData L t, 1 < (b.1 t : ℝ) := by
  have hspImpl : Nonempty (FieldPointAbsoluteValueStrictData L t) := by
    obtain ⟨hPolynomialMembership, π, hπ, -⟩ := ExpSpanBoundCondition.maximalIdealEqLog (arithmeticEffectiveForm_14 (L := L) (t := t))
    haveI := hPolynomialMembership
    haveI : Infinite (PlaceImpl L (arithmeticEffectiveForm_14 (L := L) (t := t)).1) := IsDomainHenselianLocalRingCondition.ratFunc_8 L _
    obtain ⟨P⟩ := (inferInstance : Nonempty (PlaceImpl L (arithmeticEffectiveForm_14 (L := L) (t := t)).1))
    obtain ⟨b, -⟩ := hπ P
    exact ⟨b⟩
  obtain ⟨b⟩ := hspImpl
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨b, ?_⟩
    by_contra hle
    push_neg at hle
    have := Real.log_nonpos (NNReal.coe_nonneg _) hle
    unfold logLeNatAbs at h
    linarith
  · have hNeInProof : t - algebraMap L Ω c ≠ 0 := fun h0 =>
      hB.trans (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c)
    obtain ⟨hDslopeIdentity, spanUniv_33⟩ := ExpSpanBoundCondition.product _ hNeInProof
    have hex : ∃ b' : FieldPointAbsoluteValueStrictData L t, logLeNatAbs (b'.1 (t - algebraMap L Ω c)) < 0 := by
      by_contra hno
      push_neg at hno
      have := valuePos_270 ExpSpanBoundCondition hDslopeIdentity hno b (by rw [hc]; norm_num)
      linarith
    obtain ⟨b', hb'⟩ := hex
    refine ⟨b', ?_⟩
    have h1 : 1 < (b'.1 (t - algebraMap L Ω c) : ℝ) := by
      by_contra hle
      push_neg at hle
      have := Real.log_nonpos (NNReal.coe_nonneg _) hle
      unfold logLeNatAbs at hb'
      linarith
    have h3 := algebraMapLeOne_8 b' c
    have h4 : (b'.1 (t - algebraMap L Ω c) : ℝ) ≤ max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) := by
      exact_mod_cast b'.1.map_sub t (algebraMap L Ω c)
    by_contra hle
    push_neg at hle
    have : max (b'.1 t : ℝ) (b'.1 (algebraMap L Ω c)) ≤ 1 := max_le hle h3
    linarith

end

end MaxLeAddOfNonnegEqZeroTheory

open FunctionFieldCurves MaxLeAddOfNonnegEqZeroTheory in
theorem hliveMean_2 : TopConditionCondition_4 := by
  intro IsDomainHenselianLocalRingCondition SubmoduleCompletionIterateCondition hlive_2 L Ω _ _ _ τ hB r n N x γ hlive hneg
  have ExpSpanBoundCondition := SubmoduleCompletionIterateCondition.mean L Ω τ hB
  haveI := hB.char
  obtain ⟨f, rEqZero, hf⟩ := hneg
  have hs : ∃ i : Fin r, x (2 * (i : ℕ)) ≠ 0 := let ⟨i, hi, h⟩ := hlive.1; ⟨⟨i, hi⟩, h⟩
  have ht : ∃ i : Fin r, x (2 * (i : ℕ) + 1) ≠ 0 := let ⟨i, hi, h⟩ := hlive.2; ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty (Fin r) := ⟨hs.choose⟩
  have inlInProof_57 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hA := logGt_15 ExpSpanBoundCondition (fun i : Fin r => x (2 * (i : ℕ))) hs
  have hC := logGt_15 ExpSpanBoundCondition (fun i : Fin r => x (2 * (i : ℕ) + 1)) ht
  obtain ⟨hsfImpl, hmf⟩ := ExpSpanBoundCondition.product f rEqZero
  obtain ⟨hDivMulCancelIdentity, -⟩ := ExpSpanBoundCondition.product τ inlInProof_57
  have hBf : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L τ => (-1 : ℝ) * logLeNatAbs (b.1 f) :=
    ExpSpanBoundCondition.map₂ (fun u _ => (-1) * u) _ _ (by norm_num) hsfImpl hsfImpl
  have hP : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L τ => max 0 ((-1 : ℝ) * logLeNatAbs (b.1 τ)) :=
    ExpSpanBoundCondition.map₂ (fun u _ => max 0 ((-1) * u)) _ _ (by norm_num) hDivMulCancelIdentity hDivMulCancelIdentity
  have hMulIdentity_288 : eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L τ => (-1 : ℝ) * logLeNatAbs (b.1 f)) = 0 := by
    rw [mulIdentity_2 ExpSpanBoundCondition (-1) hsfImpl, hmf, mul_zero]
  have hMStrictBound_2 : 0 < eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L τ => max 0 ((-1 : ℝ) * logLeNatAbs (b.1 τ)) := by
    obtain ⟨b0Impl, hb0Impl⟩ := oneStrictBound_112 ExpSpanBoundCondition IsDomainHenselianLocalRingCondition hB
    refine valuePos_270 ExpSpanBoundCondition hP (fun b => le_max_left _ _) b0Impl ?_
    have : 0 < Real.log (b0Impl.1 τ : ℝ) := Real.log_pos hb0Impl
    refine lt_max_of_lt_right ?_
    unfold logLeNatAbs
    linarith
  have hfac : ∀ b : FieldPointAbsoluteValueStrictData L τ, absoluteValueInProof_4 b.1 ((N + 1).factorial : Ω) = 1 := fun b => by
    rw [absoluteValueIdentity_2, ← map_natCast (algebraMap L Ω),
      b.2.1 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), NNReal.coe_one]
  have hptImpl : ∀ b : FieldPointAbsoluteValueStrictData L τ, (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) +
      (-1 : ℝ) * logLeNatAbs (b.1 f) + max 0 ((-1 : ℝ) * logLeNatAbs (b.1 τ)) ≤
        (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) := by
    intro b
    obtain ⟨l, hl⟩ : ∃ l : Fin r, (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ) := exists_eq_ciSup_of_finite
    obtain ⟨i, hi⟩ : ∃ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) =
        ⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ) := exists_eq_ciSup_of_finite
    have hLtOfLtOfLeIdentity : 0 < (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) := by
      obtain ⟨j, hj⟩ := ht
      rw [hl]
      exact (factorizationStrictBound b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) (Set.finite_range _).bddAbove j)
    have hSPos : 0 < (b.1 (x (2 * (i : ℕ))) : ℝ) := by
      obtain ⟨j, hj⟩ := hs
      rw [hi]
      exact (factorizationStrictBound b.1 hj).trans_le
        (le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ))) : ℝ)) (Set.finite_range _).bddAbove j)
    have htlImpl : x (2 * (l : ℕ) + 1) ≠ 0 := fun h => by rw [h, map_zero] at hLtOfLtOfLeIdentity; simp at hLtOfLtOfLeIdentity
    have hFactorialEqFactorialPos := factorizationStrictBound b.1 rEqZero
    have hZeroLtIffIdentity := factorizationStrictBound b.1 inlInProof_57
    have key : ∀ e ≤ 1, (b.1 f : ℝ) * (b.1 (x (2 * (i : ℕ))) : ℝ) ^ n * (b.1 τ : ℝ) ^ e ≤
        (b.1 (x (2 * (l : ℕ) + 1)) : ℝ) ^ n := by
      intro e he
      rcases hf l l.2 i i.2 e he with h | hc
      · exact absurd h htlImpl
      have hz : ∀ u, absoluteValueInProof_4 b.1 (if u % 2 = 0 then algebraMap L Ω (γ (u / 2))
          else aevalEqRange r x u / x (2 * (l : ℕ) + 1)) ≤ 1 := by
        intro u
        rw [absoluteValueIdentity_2]
        split_ifs with hu
        · exact algebraMapLeOne_8 b (γ (u / 2))
        · unfold aevalEqRange
          split_ifs with hu2
          · obtain ⟨j, rfl⟩ : ∃ j, u = 2 * j + 1 := ⟨u / 2, by omega⟩
            have hj : j < r := by omega
            rw [map_div₀, NNReal.coe_div, div_le_one hLtOfLtOfLeIdentity]
            have := le_ciSup (f := fun i : Fin r => (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))
              (Set.finite_range _).bddAbove ⟨j, hj⟩
            rw [← hl] at this
            exact this
          · rw [zero_div, map_zero]; simp
      have := (hlive_2.le (absoluteValueInProof_4 b.1) hc hz).2 (isNonarchimedeanAbsoluteValue_7 b.1)
      rw [hfac, one_mul, absoluteValueIdentity_2, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow] at this
      push_cast at this
      rwa [div_le_one (pow_pos hLtOfLtOfLeIdentity n)] at this
    have mvPolynomialInProof := key 0 (by norm_num)
    have k1Impl := key 1 le_rfl
    simp only [pow_zero, mul_one, pow_one] at mvPolynomialInProof k1Impl
    have analyticAtInProof := Real.log_le_log (by positivity) mvPolynomialInProof
    have l1 := Real.log_le_log (by positivity) k1Impl
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at analyticAtInProof
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at l1
    rw [← hi, ← hl]
    unfold logLeNatAbs
    rcases le_total (Real.log (b.1 τ : ℝ)) 0 with hθ | hθ
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have h1 : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ)) :=
    ExpSpanBoundCondition.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hA hA
  have h2 := ExpSpanBoundCondition.map₂ (fun u v => u + v) _ _ (by simp) h1 hBf
  have h3 := ExpSpanBoundCondition.map₂ (fun u v => u + v) _ _ (by simp) h2 hP
  have h4 : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L τ => (n : ℝ) * Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)) :=
    ExpSpanBoundCondition.map₂ (fun u _ => (n : ℝ) * u) _ _ (by simp) hC hC
  have hm := cardBound_15 ExpSpanBoundCondition h3 h4 hptImpl
  rw [addEqZero_3 ExpSpanBoundCondition h2 hP, addEqZero_3 ExpSpanBoundCondition h1 hBf, mulIdentity_2 ExpSpanBoundCondition _ hA, mulIdentity_2 ExpSpanBoundCondition _ hC, hMulIdentity_288] at hm
  show eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) <
    eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ)))
  by_contra hcon
  push_neg at hcon
  have : (n : ℝ) * eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ) + 1)) : ℝ))) ≤
      (n : ℝ) * eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L τ => Real.log (⨆ i : Fin r, (b.1 (x (2 * (i : ℕ))) : ℝ))) :=
    mul_le_mul_of_nonneg_left hcon (Nat.cast_nonneg n)
  linarith

end Arithmetic.EffectiveFormImpl
