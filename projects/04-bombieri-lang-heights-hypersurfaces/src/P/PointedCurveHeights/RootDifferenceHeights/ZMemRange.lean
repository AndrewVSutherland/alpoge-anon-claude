import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

namespace ltOrGeStarIdentity

lemma oneBound_368 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp)
    (fun a => map_neg_eq_map w a) hw

lemma oneBound_29 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℕ) : w (n : K) ≤ 1 := by
  simpa using oneBound_368 w hw (n : ℤ)

lemma mBound_7 {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : m ∣ n) : w (n : K) ≤ w (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (oneBound_368 w hw k)

lemma castKeyEq {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : IsCoprime m n) : w (m : K) = 1 ∨ w (n : K) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : (a : K) * m + (b : K) * n = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have key := hw ((a : K) * m) ((b : K) * n)
  rw [h1, map_one, map_mul, map_mul] at key
  have ha := oneBound_368 w hw a
  have hb := oneBound_368 w hw b
  have hm1 := oneBound_368 w hw m
  have hn1 := oneBound_368 w hw n
  have e1 : w (a : K) * w (m : K) ≤ w (m : K) :=
    mul_le_of_le_one_left (w.nonneg _) ha
  have e2 : w (b : K) * w (n : K) ≤ w (n : K) :=
    mul_le_of_le_one_left (w.nonneg _) hb
  by_contra hc
  push Not at hc
  have : max (w (a : K) * w (m : K)) (w (b : K) * w (n : K)) < 1 :=
    max_lt (lt_of_le_of_lt e1 (lt_of_le_of_ne hm1 hc.1))
      (lt_of_le_of_lt e2 (lt_of_le_of_ne hn1 hc.2))
  linarith

lemma primeLtOne {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {n : ℤ} (hn : n ≠ 0) (h : w (n : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n ∧ w (p : K) < 1 := by
  by_contra hc
  push Not at hc
  have habs : w ((n.natAbs : ℕ) : K) = w (n : K) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice n with h' | h' <;> rw [h']
    push_cast
    exact map_neg_eq_map w (n : K)
  have hprodImpl : ((n.natAbs : ℕ) : K) =
      ∏ p ∈ n.natAbs.primeFactors, (p : K) ^ n.natAbs.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have honeImpl : w ((n.natAbs : ℕ) : K) = 1 := by
    rw [hprodImpl, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [map_pow, le_antisymm (oneBound_29 w hw p) (hc p hpp hdvd), one_pow]
  linarith

end ltOrGeStarIdentity

namespace ltOrGeStarIdentity

def zMemRange (a b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors, p

lemma clsPos (a b : ℤ) : 0 < zMemRange a b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos

lemma clsDvdNatAbs (a b : ℤ) : (zMemRange a b : ℤ) ∣ b := by
  refine Int.natCast_dvd.mpr (dvd_trans ?_ (Nat.prod_primeFactors_dvd _))
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

lemma coprimeInProof_4 {a : ℤ} (ha : a ≠ 0) (b : ℤ) : IsCoprime (zMemRange a b : ℤ) a := by
  have hcop : Nat.Coprime (zMemRange a b) a.natAbs := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd =>
      hp'.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, Int.natAbs_ne_zero.mpr ha⟩)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hcop

lemma maxIdentity_4 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : idealMembership (a * b) = idealMembership a * zMemRange a b := by
  unfold idealMembership zMemRange
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  push_cast
  rfl

lemma unfoldGt {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {a b : ℤ} (hb : b ≠ 0) {l : ℕ} (hl : l.Prime) (hlb : (l : ℤ) ∣ b) (hla : ¬ (l : ℤ) ∣ a)
    (hwl : w (l : K) < 1) : w (zMemRange a b : K) = w (l : K) := by
  have hl' : l ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors := by
    rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨⟨hl, Int.natCast_dvd.mp hlb, Int.natAbs_ne_zero.mpr hb⟩,
      fun h => hla (Int.natCast_dvd.mpr h.2.1)⟩
  unfold zMemRange
  rw [← Finset.mul_prod_erase _ _ hl', Nat.cast_mul, map_mul]
  set S := (b.natAbs.primeFactors \ a.natAbs.primeFactors).erase l
  have hc : IsCoprime (l : ℤ) ((∏ x ∈ S, x : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact (Nat.coprime_primes hl
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp'.2).1)).mpr (Ne.symm hp'.1)
  rcases castKeyEq w hw hc with h | h
  · simp only [Int.cast_natCast] at h
    linarith
  · simp only [Int.cast_natCast] at h
    rw [h, mul_one]

end ltOrGeStarIdentity

namespace ltOrGeStarIdentity

lemma yBound_2 {x y : ℝ} (hx1 : x ≤ 1) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma xLeMul_9 {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ a ^ 2)
    (h2 : x ≤ b ^ 2) : x ≤ a * b := by
  have h3 : x ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 hx (sq_nonneg a)
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg ha hb) two_ne_zero).mp h3

lemma discrLeMatrixIdentity_2 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : CharZeroAbsoluteValueCondition_10) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : AlgebraMapLeadingCoeffCondition f α) :
    w ((((f.discr : ℚ) / (zMemRange f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)) : ℚ)) : K) ≤
      matrixIdentity_59 w α ^ (d * (d - 1)) := by
  obtain ⟨h1, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ matrixIdentity_59 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hP0 : (0 : ℝ) < w (zMemRange f.discr f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast (clsPos _ _).ne')
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hP0 _)]
  by_cases h : w (zMemRange f.discr f.leadingCoeff : K) = 1
  · rw [h, one_pow, mul_one]
    exact h1
  · have hD1 : w (f.discr : K) = 1 := by
      rcases castKeyEq w hw (coprimeInProof_4 hD f.leadingCoeff) with h' | h'
      · simp only [Int.cast_natCast] at h'
        exact absurd h' h
      · exact h'
    have hle : w (f.leadingCoeff : K) ≤ w (zMemRange f.discr f.leadingCoeff : K) := by
      have := mBound_7 w hw (clsDvdNatAbs f.discr f.leadingCoeff)
      simpa only [Int.cast_natCast] using this
    rw [hD1] at h2 ⊢
    have hProjectiveVarietiesBound : 1 ≤ w (f.leadingCoeff : K) * matrixIdentity_59 w α :=
      (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (w.nonneg _) hW) two_ne_zero).mp
        (by simpa using h2)
    have hPW : 1 ≤ matrixIdentity_59 w α * w (zMemRange f.discr f.leadingCoeff : K) := by
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ hPW

lemma discrLeMatrixIdentity {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : CharZeroAbsoluteValueCondition_10) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (α : Fin d → K) (hα : AlgebraMapLeadingCoeffCondition f α) :
    w ((((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2 : ℚ)) : K) ≤ matrixIdentity_59 w α ^ 2 := by
  obtain ⟨-, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hA0Impl : (0 : ℝ) < w (f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast leadingCoeff_ne_zero.mpr hf)
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hA0Impl _)]
  nlinarith

end ltOrGeStarIdentity

namespace ltOrGeStarIdentity

lemma discrLeMatrixIdentity_3 {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : CharZeroAbsoluteValueCondition_10) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : AlgebraMapLeadingCoeffCondition f α) :
    w ((((d : ℚ) * f.discr / ((f.leadingCoeff : ℚ) * (zMemRange f.leadingCoeff f.discr : ℚ)) : ℚ)) :
      K) ≤ matrixIdentity_59 w α ^ 1 := by
  obtain ⟨-, h2, h3⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ matrixIdentity_59 w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hA0Impl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hwA : (0 : ℝ) < w (f.leadingCoeff : K) := w.pos (by exact_mod_cast hA0Impl)
  have hDerivativeEqPos : (0 : ℝ) < w (f.discr : K) := w.pos (by exact_mod_cast hD)
  have hP0 : (0 : ℝ) < w (zMemRange f.leadingCoeff f.discr : K) :=
    w.pos (by exact_mod_cast (clsPos _ _).ne')
  have hd1Impl := oneBound_29 w hw d
  have hD1 := oneBound_368 w hw f.discr
  have hA1 := oneBound_368 w hw f.leadingCoeff
  have hWdPos := w.nonneg (d : K)
  push_cast
  rw [map_div₀, map_mul, map_mul, pow_one, div_le_iff₀ (mul_pos hwA hP0)]
  by_cases hA : w (f.leadingCoeff : K) < 1
  · have hP : w (zMemRange f.leadingCoeff f.discr : K) = 1 := by
      rcases castKeyEq w hw (coprimeInProof_4 hA0Impl f.discr) with h | h
      · simpa only [Int.cast_natCast] using h
      · exact absurd h hA.ne
    rw [hP, mul_one]
    have := yBound_2 hD1 (mul_nonneg hwA.le hW) h2
    nlinarith
  · have hA' : w (f.leadingCoeff : K) = 1 := le_antisymm hA1 (not_lt.mp hA)
    rw [hA', one_mul] at h2 ⊢
    have hPle : w (f.discr : K) ≤ w (zMemRange f.leadingCoeff f.discr : K) := by
      have := mBound_7 w hw (clsDvdNatAbs f.leadingCoeff f.discr)
      simpa only [Int.cast_natCast] using this
    by_cases hW1Impl : 1 ≤ matrixIdentity_59 w α
    · nlinarith
    · push Not at hW1Impl
      have hMatrixIdentityIdentity_3 : matrixIdentity_59 w α ^ 2 ≤ matrixIdentity_59 w α := by nlinarith
      have hDiscrIdentity_2 : w (f.discr : K) < 1 := by nlinarith
      obtain ⟨l, hl, hOneLeLogDiscr, hwl⟩ := primeLtOne w hw hD hDiscrIdentity_2
      have hlAImpl : ¬ (l : ℤ) ∣ f.leadingCoeff := fun h => by
        have := mBound_7 w hw h
        simp only [Int.cast_natCast] at this
        linarith
      rw [unfoldGt w hw hD hl hOneLeLogDiscr hlAImpl hwl]
      have hWlPos : (0 : ℝ) < w (l : K) := w.pos (by exact_mod_cast hl.ne_zero)
      by_cases hdl : w (d : K) < 1
      · have hLdNonneg : (l : ℤ) ∣ (d : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (l : ℤ) (d : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr
              fun h => hnd (Int.natCast_dvd_natCast.mpr h))
          rcases castKeyEq w hw hcop with h | h <;> simp only [Int.cast_natCast] at h <;>
            linarith
        have hdle : w (d : K) ≤ w (l : K) := by
          have := mBound_7 w hw hLdNonneg
          simpa only [Int.cast_natCast] using this
        nlinarith
      · have hd' : w (d : K) = 1 := le_antisymm hd1Impl (not_lt.mp hdl)
        have h3Impl := h3 l hl hwl (by rw [map_mul, hd', hA', one_mul]) hW1Impl
        have hpowImpl : w (l : K) ^ (d - 1) ≤ w (l : K) ^ 2 :=
          pow_le_pow_of_le_one hWlPos.le hwl.le (by omega)
        have := xLeMul_9 hDerivativeEqPos.le hWlPos.le hW (by linarith) h2
        rw [hd']
        nlinarith

end ltOrGeStarIdentity

namespace ltOrGeStarIdentity

lemma evalIff_21 {f : ℤ[X]} {α : ℂ} (h : α ∈ f.rootSet ℂ) :
    α ∈ (f.map (algebraMap ℤ ℂ)).roots := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def] at h
  exact h

lemma expBound_13 {s : Multiset ℂ} {α β : ℂ} (ha : α ∈ s) (hb : β ∈ s) (hNeInProof : α ≠ β) :
    α ::ₘ β ::ₘ 0 ≤ s := by
  refine (Multiset.le_iff_subset (by simp [hNeInProof])).mpr fun x hx => ?_
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

lemma multisetCardLeCardEq {f : ℤ[X]} (hf : f.natDegree ≤ 1) {α β : ℂ} (ha : α ∈ f.rootSet ℂ)
    (hb : β ∈ f.rootSet ℂ) : α = β := by
  by_contra hNeInProof
  have h := Multiset.card_le_card (expBound_13 (evalIff_21 ha) (evalIff_21 hb) hNeInProof)
  have h2 := Polynomial.card_roots' (f.map (algebraMap ℤ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h2
  simp only [Multiset.card_cons, Multiset.card_zero] at h
  omega

lemma dEqFinsupp (polynomialInProof_117 : CharZeroFaithfulSMulCondition) {f : ℤ[X]} (hfd : f.natDegree = 2) {α β : ℂ}
    (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (hNeInProof : α ≠ β) :
    (f.discr : ℂ) = (f.leadingCoeff : ℂ) ^ 2 * (α - β) ^ 2 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hgd : (f.map (algebraMap ℤ ℂ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hfd]
  have hcard : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = (f.map (algebraMap ℤ ℂ)).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hroots : (f.map (algebraMap ℤ ℂ)).roots = α ::ₘ β ::ₘ 0 :=
    (Multiset.eq_of_le_of_card_le (expBound_13 (evalIff_21 ha) (evalIff_21 hb) hNeInProof)
      (by rw [hcard, hgd]; simp)).symm
  have hIs : AlgebraMapLeadingCoeffCondition f ![α, β] := by
    unfold AlgebraMapLeadingCoeffCondition
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hroots, Polynomial.leadingCoeff_map_of_injective hinj] at this
    rw [← this]
    simp [Fin.prod_univ_two]
  obtain ⟨-, h⟩ := polynomialInProof_117 ℤ ℂ f 2 ![α, β] hf hIs
  have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, e0, e1] at h
  exact h

end ltOrGeStarIdentity

namespace ltOrGeStarIdentity

lemma xLeMin {x B a b r : ℝ} (ha : x ≤ B * a * r) (hb : x ≤ B * b * r) :
    x ≤ B * min a b * r := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

lemma xLeMul_2 {x Bc R leadingCoeffInProof_6 matrixZModEqProd P Y ddImpl : ℝ} (hBc : 0 ≤ Bc) (hValueNonneg_84 : 0 ≤ leadingCoeffInProof_6) (hRangeIdentity_4 : 0 ≤ matrixZModEqProd)
    (hY : 0 ≤ Y) (hP : 0 < P) (hd : 1 ≤ ddImpl) (hR : R = matrixZModEqProd * P)
    (h : x ≤ Bc * (R * leadingCoeffInProof_6) * (Y / P)) : x ≤ Bc * ddImpl * (matrixZModEqProd * Y) * leadingCoeffInProof_6 := by
  have e : Bc * (matrixZModEqProd * P * leadingCoeffInProof_6) * (Y / P) = Bc * (matrixZModEqProd * Y) * leadingCoeffInProof_6 := by
    field_simp
  rw [hR, e] at h
  have : 0 ≤ Bc * (matrixZModEqProd * Y) * leadingCoeffInProof_6 := by positivity
  nlinarith

lemma mulBoundInProof_139 {x Bc R leadingCoeffInProof_6 submoduleValuationSubring matrixZModEqProd Y a ddImpl : ℝ} (hBc : 0 ≤ Bc) (hValueNonneg_84 : 0 ≤ leadingCoeffInProof_6) (hY : 0 ≤ Y)
    (ha : 0 < a) (hd : 1 ≤ ddImpl) (hR : R ≤ submoduleValuationSubring * matrixZModEqProd) (hR0Impl : 0 ≤ R)
    (h : x ≤ Bc * (R * leadingCoeffInProof_6) * (Y / a)) : a * x ≤ Bc * ddImpl * submoduleValuationSubring * (matrixZModEqProd * Y) * leadingCoeffInProof_6 := by
  have e : a * (Bc * (R * leadingCoeffInProof_6) * (Y / a)) = Bc * R * Y * leadingCoeffInProof_6 := by
    field_simp
  have h1 : a * x ≤ Bc * R * Y * leadingCoeffInProof_6 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h2 : Bc * R * Y * leadingCoeffInProof_6 ≤ Bc * (submoduleValuationSubring * matrixZModEqProd) * Y * leadingCoeffInProof_6 := by
    gcongr
  have : 0 ≤ Bc * (submoduleValuationSubring * matrixZModEqProd) * Y * leadingCoeffInProof_6 := by
    have : 0 ≤ submoduleValuationSubring * matrixZModEqProd := le_trans hR0Impl hR
    positivity
  nlinarith

lemma mulBoundInProof_194 {x Bc R leadingCoeffInProof_6 submoduleValuationSubring P Y a ddImpl : ℝ} (hBc : 0 ≤ Bc) (hValueNonneg_84 : 0 ≤ leadingCoeffInProof_6) (hY : 0 ≤ Y)
    (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ ddImpl) (hABound_2 : submoduleValuationSubring ≤ a) (hR : R = submoduleValuationSubring * P)
    (h : x ≤ Bc * (R * leadingCoeffInProof_6) * (ddImpl * Y / (a * P))) :
    a * x ≤ Bc * ddImpl * submoduleValuationSubring * Y * leadingCoeffInProof_6 ∧ x ≤ Bc * ddImpl * Y * leadingCoeffInProof_6 := by
  have e : a * (Bc * (submoduleValuationSubring * P * leadingCoeffInProof_6) * (ddImpl * Y / (a * P))) = Bc * ddImpl * submoduleValuationSubring * Y * leadingCoeffInProof_6 := by
    field_simp
  rw [hR] at h
  have h1 : a * x ≤ Bc * ddImpl * submoduleValuationSubring * Y * leadingCoeffInProof_6 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  refine ⟨h1, ?_⟩
  have h2 : Bc * ddImpl * submoduleValuationSubring * Y * leadingCoeffInProof_6 ≤ a * (Bc * ddImpl * Y * leadingCoeffInProof_6) := by
    have : 0 ≤ Bc * ddImpl * Y * leadingCoeffInProof_6 := by positivity
    nlinarith
  have h3 : a * x ≤ a * (Bc * ddImpl * Y * leadingCoeffInProof_6) := le_trans h1 h2
  exact le_of_mul_le_mul_left h3 ha

end ltOrGeStarIdentity

namespace ltOrGeStarIdentity

lemma starIdentity (polynomialInProof_117 : CharZeroFaithfulSMulCondition) (hS : AddSubmonoidCoeffCondition) {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hD : f.discr ≠ 0) {α β : ℂ} (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    ‖α - β‖ ≤ 1 * minDiscr f * idealMembership (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ 1 * idealMembership f.leadingCoeff *
        min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) *
          idealMembership (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hA0Impl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hA1 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs hA0Impl
  have hD1 : 1 ≤ |(f.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have hs2Impl : √|(f.discr : ℝ)| ^ 2 = |(f.discr : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ √|(f.discr : ℝ)| := Real.sqrt_nonneg _
  have boundedDegree_140 : √|(f.discr : ℝ)| ≤ |(f.discr : ℝ)| := by nlinarith
  have key : |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ √|(f.discr : ℝ)| := by
    by_cases hNeInProof : α = β
    · rw [hNeInProof, sub_self, norm_zero, mul_zero]
      exact hs0
    · have h := congrArg norm (dEqFinsupp polynomialInProof_117 hfd ha hb hNeInProof)
      simp only [norm_mul, norm_pow, Complex.norm_intCast] at h
      have : (|(f.leadingCoeff : ℝ)| * ‖α - β‖) ^ 2 = √|(f.discr : ℝ)| ^ 2 := by
        rw [mul_pow, ← h, hs2Impl]
      exact le_of_eq ((pow_left_inj₀ (by positivity) hs0 two_ne_zero).mp this)
  have hx0 : 0 ≤ ‖α - β‖ := norm_nonneg _
  have hx : ‖α - β‖ ≤ √|(f.discr : ℝ)| := by nlinarith
  have hR : 1 ≤ idealMembership (f.leadingCoeff * f.discr) ^ ε := Real.one_le_rpow (hS.1 _).1 hε.le
  have hABound_2 : 1 ≤ idealMembership f.leadingCoeff := (hS.1 _).1
  have hRangeIdentity_4 : 1 ≤ idealMembership f.discr := (hS.1 _).1
  have hdb : minDiscr f = min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) := by
    unfold minDiscr
    rw [hfd, Real.sqrt_eq_rpow]
    norm_num
  have hm : √|(f.discr : ℝ)| ≤ min |(f.discr : ℝ)| (idealMembership f.discr * √|(f.discr : ℝ)|) :=
    le_min boundedDegree_140 (by nlinarith)
  have hm0 := le_trans hs0 hm
  have sqrtCard_3 : 1 ≤ idealMembership f.leadingCoeff * idealMembership (f.leadingCoeff * f.discr) ^ ε := by nlinarith
  rw [hdb]
  constructor
  · nlinarith
  · nlinarith

end ltOrGeStarIdentity

theorem ltOrGeStarIdentity : RothUniformConditionCondition := by
  intro polynomialInProof_117 hS hL hC d ε hε
  rcases lt_or_ge d 3 with hd | hd
  · by_cases hd2Impl : d = 2
    · subst hd2Impl
      exact ⟨1, fun f hfd hD α hα β hβ => ltOrGeStarIdentity.starIdentity polynomialInProof_117 hS hfd hD hα hβ ε hε⟩
    · refine ⟨0, fun f hfd hD α hα β hβ => ?_⟩
      rw [ltOrGeStarIdentity.multisetCardLeCardEq (by omega) hα hβ]
      simp
  · obtain ⟨Bc, hValueNonneg_82, hBc⟩ := hC d ε hε
    refine ⟨Bc * d, fun f hfd hD α hα β hβ => ?_⟩
    have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
    have hA0Impl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hP1 : (0 : ℝ) < (ltOrGeStarIdentity.zMemRange f.discr f.leadingCoeff : ℝ) := by
      exact_mod_cast ltOrGeStarIdentity.clsPos _ _
    have hdimLe : (0 : ℝ) < (ltOrGeStarIdentity.zMemRange f.leadingCoeff f.discr : ℝ) := by
      exact_mod_cast ltOrGeStarIdentity.clsPos _ _
    have hLogIdentity_33 : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast hA0Impl)
    have r1 := hBc f (d * (d - 1))
      ((f.discr : ℚ) / (ltOrGeStarIdentity.zMemRange f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1))) hfd hD hN
      (div_ne_zero (by exact_mod_cast hD)
        (pow_ne_zero _ (by exact_mod_cast (ltOrGeStarIdentity.clsPos _ _).ne')))
      (fun K _ _ γ w hγ =>
        ltOrGeStarIdentity.discrLeMatrixIdentity_2 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
      (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast hA0Impl)))
      (fun K _ _ γ w hγ =>
        ltOrGeStarIdentity.discrLeMatrixIdentity w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
    have addBound := hBc f 1 ((d : ℚ) * f.discr /
        ((f.leadingCoeff : ℚ) * (ltOrGeStarIdentity.zMemRange f.leadingCoeff f.discr : ℚ))) hfd hD one_pos
      (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
        (mul_ne_zero (by exact_mod_cast hA0Impl)
          (by exact_mod_cast (ltOrGeStarIdentity.clsPos _ _).ne')))
      (fun K _ _ γ w hγ =>
        ltOrGeStarIdentity.discrLeMatrixIdentity_3 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have hS1 := hS.1
    have hR1 : 1 ≤ idealMembership (f.leadingCoeff * f.discr) := (hS1 _).1
    have hEvalGt : idealMembership (f.leadingCoeff * f.discr) ^ (1 + ε) =
        idealMembership (f.leadingCoeff * f.discr) * idealMembership (f.leadingCoeff * f.discr) ^ ε :=
      Real.rpow_one_add' (by linarith) (by linarith)
    have hValueNonneg_84 : 0 ≤ idealMembership (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
    have hRA := ltOrGeStarIdentity.maxIdentity_4 hA0Impl hD
    have hRD : idealMembership (f.leadingCoeff * f.discr) =
        idealMembership f.discr * ltOrGeStarIdentity.zMemRange f.discr f.leadingCoeff := by
      rw [mul_comm]
      exact ltOrGeStarIdentity.maxIdentity_4 hD hA0Impl
    have factorialInProof_189 : idealMembership (f.leadingCoeff * f.discr) ≤ idealMembership f.leadingCoeff * idealMembership f.discr :=
      (hS1 _).2.2 _
    have hIdealMembershipIdentity_3 : 1 ≤ idealMembership f.discr := (hS1 _).1
    have hIdealMembershipIdentity_2 : idealMembership f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 hA0Impl
    have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [hEvalGt] at r1 r2 addBound
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 addBound
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
    rw [Nat.cast_one, inv_one, Real.rpow_one] at addBound
    have hexpImpl : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
    rw [hexpImpl] at r1
    have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [← hsq] at r2
    have b1Impl := ltOrGeStarIdentity.xLeMul_2 hValueNonneg_82 hValueNonneg_84 (by linarith) (by positivity) hP1 hd1Impl hRD r1
    have b2Impl := ltOrGeStarIdentity.mulBoundInProof_139 hValueNonneg_82 hValueNonneg_84 (Real.sqrt_nonneg _) hLogIdentity_33 hd1Impl factorialInProof_189
      (by linarith) r2
    obtain ⟨b3Impl, b4Impl⟩ := ltOrGeStarIdentity.mulBoundInProof_194 hValueNonneg_82 hValueNonneg_84 (abs_nonneg _) hLogIdentity_33 hdimLe
      (by linarith) hIdealMembershipIdentity_2 hRA addBound
    unfold minDiscr
    rw [hfd]
    exact ⟨ltOrGeStarIdentity.xLeMin b4Impl b1Impl, ltOrGeStarIdentity.xLeMin b3Impl b2Impl⟩

end Arithmetic.MilnorWood.CoversAndRothBounds
