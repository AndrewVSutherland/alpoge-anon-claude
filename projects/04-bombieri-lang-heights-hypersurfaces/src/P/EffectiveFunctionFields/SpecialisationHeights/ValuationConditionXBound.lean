import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Arithmetic.V.EffectiveForm

section Values
variable {K E : Type} [Field K] [Field E] (z : FieldPointAbsoluteValueStrictData K E)

private lemma pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by simp [FieldPointAbsoluteValueStrictData.val, h]

private lemma valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]; exact map_zero z.φ

private lemma algebraMapInProof_2 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [pointEq z h, pointEq z h', pointEq z (z.A.mul_mem h h')]; exact map_mul z.φ ⟨y, h⟩ ⟨y', h'⟩

private lemma valuationEqUnder {y : K} (h : y ∈ z.A) (k : ℕ) : z.val (y ^ k) = z.val y ^ k := by
  rw [pointEq z h, pointEq z (z.A.pow_mem h k)]; exact map_pow z.φ ⟨y, h⟩ k

private lemma eqOrNeInvZeroEq {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y⁻¹ = (z.val y)⁻¹ ∧ z.val y ≠ 0 := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by
    rw [← algebraMapInProof_2 z h h', mul_inv_cancel₀ h0, pointEq z z.A.one_mem]; exact map_one z.φ
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

private lemma valuationIdentity_22 {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) (k : ℤ) :
    y ^ k ∈ z.A ∧ z.val (y ^ k) = z.val y ^ k := by
  obtain ⟨hvImpl, -⟩ := eqOrNeInvZeroEq z h h' h0
  cases k with
  | ofNat k => simpa using ⟨z.A.pow_mem h k, valuationEqUnder z h k⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← hvImpl]
    exact ⟨z.A.pow_mem h' _, valuationEqUnder z h' _⟩

private lemma mvPolynomialIdentity_3 {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  have hsub : aeval w P = z.A.subtype.toIntAlgHom (aeval (fun i => (⟨w i, hw i⟩ : z.A)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨hsub ▸ Subtype.prop _, ?_⟩
  have hvalImpl : z.val ∘ w = fun i => z.φ.toIntAlgHom ⟨w i, hw i⟩ := funext fun i => pointEq z (hw i)
  rw [hvalImpl, ← MvPolynomial.comp_aeval_apply, pointEq z (hsub ▸ Subtype.prop _)]
  exact congrArg z.φ (Subtype.ext (hsub.trans rfl))

end Values

private lemma mvPolynomialIdentity_7 {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (w : σ → K) (P : MvPolynomial σ ℤ) :
    ι (aeval w P) = aeval (ι ∘ w) P :=
  MvPolynomial.comp_aeval_apply w ι.toIntAlgHom P

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, (boundedDegree_2 _ Unit g g' H H).1 hg hb, hx⟩


private def submoduleInProof_4.indepInProof_4 {n : ℕ} (X : submoduleInProof_4 n) : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

section Growth
variable {G G' : ℕ → ℕ}

private lemma bStrictBound_3 (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)) (hG.2 b)

private lemma powBoundInProof_173 (hG : ValuationCondition G) {i k b b' : ℕ} (hik : i ≤ k) (hb : b ≤ b') : G^[i] b ≤ G^[k] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Function.iterate_add_apply]
  refine hG.1.iterate i (hb.trans ?_)
  clear hik
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (bStrictBound_3 hG _).le

private lemma xBound_27 (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (hx.trans (powBoundInProof_173 h.1 hi le_rfl)).trans (h.2 b)

end Growth

section Bounds
variable {σ : Type}

private lemma boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ Unit g g' P P).1 h hP

private lemma boundedDegreeMvPolynomial_74 (g : ℕ) : Bounded g (C 1 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ Unit g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private lemma boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ Unit 1 1 0 0).2.2.1 i

private lemma boundedDegreeMvPolynomial_8 (i : σ) (k : ℕ) : Bounded k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ Unit 1 1 (X i) 0).2.2.2.2.2.2.2.1 (boundedDegreeMvPolynomial i) k

private lemma boundedDegree_3 {g g' : ℕ} {P P' : MvPolynomial σ ℤ} (hP : Bounded g P) (hP' : Bounded g' P') :
    Bounded (g + g') (P * P') :=
  (boundedDegree_2 σ Unit g g' P P').2.2.2.2.2.2.1 hP hP'

end Bounds

section PairFilterLogUpdateCommData
variable {G : ℕ → ℕ} {n : ℕ} (X : submoduleInProof_4 n)

private lemma algOfSize_62 (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {ι : Type} {g : ℕ} (w : ι → X.K)
    (hw : ∀ l, AlgOfSize g X.τ (w l)) (P P' : MvPolynomial ι ℤ) (hP : Bounded g P) (hP' : Bounded g P')
    (h0 : aeval w P' ≠ 0) {y : X.K} (hy : aeval w P' * y = aeval w P) : AlgOfSize (G g) X.τ y :=
  (hR X.indepInProof_4 g ι).1 w y hw ⟨P, P', hP, hP', h0, hy⟩

private lemma algOfSize_7 (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {g : ℕ} {y : X.K} (hy : AlgOfSize g X.τ y) :
    AlgOfSize (G g) X.τ y⁻¹ :=
  (hA X.indepInProof_4 g y y hy hy).2.2.2.1

private lemma algOfSize_72 (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {g : ℕ} {a u : X.K} (ha : AlgOfSize g X.τ a)
    (hu : AlgOfSize g X.τ u) (ha0 : a ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) :
    AlgOfSize (G g) X.τ (a ^ k * u) := by
  have hw : ∀ l, AlgOfSize g X.τ (![a, u] l) := by intro l; fin_cases l <;> assumption
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine algOfSize_62 X hR ![a, u] hw (MvPolynomial.X 0 ^ k * MvPolynomial.X 1) (C 1)
      (boundedDegree (by simp at hk; omega) (boundedDegree_3 (boundedDegreeMvPolynomial_8 0 k) (boundedDegreeMvPolynomial 1))) (boundedDegreeMvPolynomial_74 g)
      (by simp) ?_
    simp
  · refine algOfSize_62 X hR ![a, u] hw (MvPolynomial.X 1) (MvPolynomial.X 0 ^ k) (boundedDegree (by omega) (boundedDegreeMvPolynomial 1))
      (boundedDegree (by simp at hk; omega) (boundedDegreeMvPolynomial_8 0 k)) (by simpa using pow_ne_zero k ha0) ?_
    simp [zpow_neg, zpow_natCast, pow_ne_zero k ha0]

end PairFilterLogUpdateCommData

private lemma evalIffIdentity_15 {K E : Type} [Field K] [Field E] (Q : System) (z : FieldPointAbsoluteValueStrictData K E) {a : K} (ha : a ∈ z.A)
    (ha' : a⁻¹ ∈ z.A) (ha0 : a ≠ 0) {u : Fin Q.N → K} (hu : ∀ i, u i ∈ z.A) (i : Fin Q.N) :
    Q.evalIff a⁻¹ u i ∈ z.A ∧ z.val (Q.evalIff a⁻¹ u i) = Q.evalIff (z.val a)⁻¹ (z.val ∘ u) i := by
  obtain ⟨hm, hvImpl⟩ := valuationIdentity_22 z ha ha' ha0 (-Q.wt i)
  have he : Q.evalIff a⁻¹ u i = a ^ (-Q.wt i) * u i := by simp [System.evalIff, inv_zpow']
  rw [he]
  refine ⟨z.A.mul_mem hm (hu i), ?_⟩
  rw [algebraMapInProof_2 z hm (hu i), hvImpl]
  simp [System.evalIff, inv_zpow']

theorem valuationConditionXBound : LiftValuationConditionCondition := by
  intro hML G G' liftInProof_39 hSLImpl _ integerInProof_17 s
  obtain ⟨hA, hR, -⟩ := hSLImpl
  have hG : ValuationCondition G := liftInProof_39.1
  refine ⟨G s, (bStrictBound_3 hG s).le, xBound_27 liftInProof_39 (i := 1) le_rfl (by norm_num), ?_⟩
  intro s₂ n m j L Q X F E _ _ _ _ _ z x f p hQ uniformPointsHbasisApply midInProof_2 hs₂ rEqZero hfsImpl hgen idealSpan_48 hp
  have hDimEqBy_4 := uniformPointsHbasisApply
  obtain ⟨hQs, hSp, toBlocksInProof_2, hSubalgebraEndMembership⟩ := hDimEqBy_4
  have hxs : ∀ q, AlgOfSize s X.τ (x q) := (hSubalgebraEndMembership _ (hQ.point X.K x toBlocksInProof_2.1).1).1.2
  have hInvZpow_3 : s ≤ s₂ := by have := bStrictBound_3 hG s; omega
  have hmem : ∀ {g : ℕ} {k : ℕ} {y : X.K}, g ≤ G^[k] s₂ → k ≤ 99 → AlgOfSize g X.τ y → y ∈ z.A :=
    fun hg hk hy => hgen _ (algOfSize (xBound_27 liftInProof_39 hg hk) hy)
  have hMvPolynomialEqZero : G s ≤ G^[1] s₂ := hG.1 hInvZpow_3
  have hwp : 0 < Q.wt p := by
    by_contra h
    exact hp (by simp [System.pow, h])
  have hpowImpl : Q.pow x p = x p ^ (Q.W / (Q.wt p).toNat) := by simp [System.pow, hwp]
  have he : Q.W / (Q.wt p).toNat ≤ s₂ := (Nat.div_le_self _ _).trans (by have := hQs.1; omega)
  have hL : L ≤ s₂ := by omega
  have hj : j ≤ s₂ := by omega
  have hsq : (s₂ + 1) ^ 2 ≤ G^[1] s₂ := (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 s₂))
  have hAlgOfSizeEqBy_2 : ∀ a, AlgOfSize s X.τ a → AlgOfSize (G' s₂) X.τ (Q.pow x p ^ L * a ^ j * f) := by
    intro a ha
    have hw : ∀ l, AlgOfSize ((s₂ + 1) ^ 2) X.τ (![x p, a, f] l) := by
      intro l
      fin_cases l
      · exact algOfSize (by nlinarith) (hxs p)
      · exact algOfSize (by nlinarith) ha
      · exact algOfSize (by nlinarith) hfsImpl
    have hb := algOfSize_62 X hR ![x p, a, f] hw
      (MvPolynomial.X 0 ^ (Q.W / (Q.wt p).toNat * L) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2) (C 1)
      (boundedDegree (by nlinarith) (boundedDegree_3 (boundedDegree_3 (boundedDegreeMvPolynomial_8 0 _) (boundedDegreeMvPolynomial_8 1 j)) (boundedDegreeMvPolynomial 2)))
      (boundedDegreeMvPolynomial_74 _) (by simp) (y := Q.pow x p ^ L * a ^ j * f) (by simp [hpowImpl, pow_mul])
    exact algOfSize (xBound_27 liftInProof_39 (show G ((s₂ + 1) ^ 2) ≤ G^[2] s₂ from hG.1 hsq) (by norm_num)) hb
  have hb0Impl : ∀ a : X.K, a ≠ 0 → Q.pow x p ^ L * a ^ j * f ≠ 0 := fun a ha0 =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ ha0)) rEqZero
  have differentiableOnEqExp : ∀ (avImpl : AbsoluteValue E ℝ) (w : Place E), (∀ y, avImpl y ≤ 1 → w.norm y ≤ 1) →
      ∃ a, AlgOfSize s X.τ a ∧ Q.HermiteCondition (z.val ∘ x) avImpl (z.val a) ∧
        X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val w (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro avImpl w hw
    obtain ⟨a, r, c, ha0, hasImpl, hcs, hHbelowHroots, hc, hbelow, zzImpl, hzzImpl, hroots⟩ :=
      integerInProof_17 s n Q X x ℝ (fun y => avImpl (z.val y)) hQ uniformPointsHbasisApply
    have ham : a ∈ z.A := hmem (k := 0) hInvZpow_3 (by norm_num) hasImpl
    have haimImpl : a⁻¹ ∈ z.A := hmem hMvPolynomialEqZero (by norm_num) (algOfSize_7 X hA hasImpl)
    have hAlgebraMapEqFinitePlace : z.val a ≠ 0 := (eqOrNeInvZeroEq z ham haimImpl ha0).2
    have hcmImpl : ∀ i, c i ∈ z.A := fun i => hmem (k := 0) hInvZpow_3 (by norm_num) (hcs.2 i)
    have hInvZpow : ∀ i, (c i)⁻¹ ∈ z.A := fun i => hmem hMvPolynomialEqZero (by norm_num) (algOfSize_7 X hA (hcs.2 i))
    have hInvZpow_2 : ∀ i, a / c i ∈ z.A := fun i => hmem hMvPolynomialEqZero (by norm_num) (hHbelowHroots.2 i)
    have hAddEqValuation_9 : ∀ i, z.val (a / c i) = z.val a / z.val (c i) := by
      intro i
      have hvc := (eqOrNeInvZeroEq z (hcmImpl i) (hInvZpow i) (hc i).1).2
      rw [eq_div_iff hvc, ← algebraMapInProof_2 z (hInvZpow_2 i) (hcmImpl i), div_mul_cancel₀ _ (hc i).1]
    refine ⟨a, hasImpl, ⟨hAlgebraMapEqFinitePlace, (zzImpl.1, z.val ∘ zzImpl.2), by rw [idealSpan_48]; exact ⟨zzImpl, hzzImpl, rfl⟩, ?_⟩, hb0Impl a ha0,
      hAlgOfSizeEqBy_2 a hasImpl, r, fun i => a / c i, ⟨hHbelowHroots.1.trans (xBound_27 liftInProof_39 hMvPolynomialEqZero (by norm_num)),
        fun i => algOfSize (xBound_27 liftInProof_39 hMvPolynomialEqZero (by norm_num)) (hHbelowHroots.2 i)⟩, ?_,
      (midInProof_2 p a ha0 hp (algOfSize (bStrictBound_3 hG s).le hasImpl)).1 r (fun i => a / c i) hHbelowHroots hbelow⟩
    · intro q hq
      rcases hroots q hq with h0 | ⟨a', hHa_2, hHroots_2, hFilter_5⟩
      · simp only [Function.comp_apply, h0, valueEqZero_2, map_zero]
        exact AbsoluteValue.nonneg _ _
      · have hInvZpow_5 : a' ∈ z.A := hmem (k := 0) hInvZpow_3 (by norm_num) hHa_2
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hQ.weights.2.2 q hq).le
        rw [hk] at hHroots_2 ⊢
        show avImpl (z.val (zzImpl.2 q)) ≤ _
        rw [← hHroots_2, zpow_natCast, zpow_natCast, valuationEqUnder z hInvZpow_5, map_pow, map_pow]
        exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) hFilter_5 _
    · intro i
      apply hw
      rw [hAddEqValuation_9 i, map_div₀]
      exact div_le_one_of_le₀ (hc i).2 (AbsoluteValue.nonneg _ _)
  have hreg : ∀ v : FinitePlace E, Q.MvPolynomialSubtypeCondition F (z.val ∘ x) v → ∃ a, AlgOfSize s X.τ a ∧
      Q.HermiteCondition (z.val ∘ x) v.1 (z.val a) ∧ X.ElimIntDegreeCondition z F v (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro v hvImpl
    obtain ⟨toSubmoduleInProof, hzvImpl, q, hq, hZcLeLog_2, hgood⟩ := hvImpl
    rw [idealSpan_48] at hzvImpl
    obtain ⟨zzImpl, hzzImpl, rfl⟩ := hzvImpl
    obtain ⟨⟨hNsImpl, hHroots_3⟩, hroots⟩ := hSubalgebraEndMembership zzImpl hzzImpl
    obtain ⟨a, hasImpl, hae⟩ := hroots q hq
    have hwq : 0 < Q.wt q := hQ.weights.2.2 q hq
    have hDetDistinct : z.val (zzImpl.2 q) ≠ 0 := hZcLeLog_2
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_zpow _ hwq.ne', eq_comm] at hae
      exact hDetDistinct (by rw [hae, valueEqZero_2])
    have ham : a ∈ z.A := hmem (k := 0) hInvZpow_3 (by norm_num) hasImpl
    have haimImpl : a⁻¹ ∈ z.A := hmem hMvPolynomialEqZero (by norm_num) (algOfSize_7 X hA hasImpl)
    have hAlgebraMapEqFinitePlace : z.val a ≠ 0 := (eqOrNeInvZeroEq z ham haimImpl ha0).2
    have hInvZpow_4 : ∀ i, zzImpl.2 i ∈ z.A := fun i => hmem (k := 0) hInvZpow_3 (by norm_num) (hHroots_3 i)
    have hxm : ∀ i, x i ∈ z.A := fun i => hmem (k := 0) hInvZpow_3 (by norm_num) (hxs i)
    have hEqCOfNatDegreeEqZeroIdentity : z.val a ^ Q.wt q = z.val (zzImpl.2 q) := by
      rw [← (valuationIdentity_22 z ham haimImpl ha0 _).2, hae]
    obtain ⟨hint, ⟨l, hl⟩, hValuationIff⟩ := hgood (z.val a) hEqCOfNatDegreeEqZeroIdentity
    have heightLeFinrank : ∀ i, (Q.evalIff a⁻¹ zzImpl.2 i) ∈ z.A ∧ z.val (Q.evalIff a⁻¹ zzImpl.2 i) = Q.evalIff (z.val a)⁻¹ (z.val ∘ zzImpl.2) i :=
      evalIffIdentity_15 Q z ham haimImpl ha0 hInvZpow_4
    have hsx : ∀ i, (Q.evalIff a⁻¹ x i) ∈ z.A ∧ z.val (Q.evalIff a⁻¹ x i) = Q.evalIff (z.val a)⁻¹ (z.val ∘ x) i :=
      evalIffIdentity_15 Q z ham haimImpl ha0 hxm
    have hvs : z.val ∘ Q.evalIff a⁻¹ zzImpl.2 = Q.evalIff (z.val a)⁻¹ (z.val ∘ zzImpl.2) := funext fun i => (heightLeFinrank i).2
    obtain ⟨hdm, hRangeNotMem⟩ := mvPolynomialIdentity_3 z (Q.evalIff a⁻¹ zzImpl.2) (fun i => (heightLeFinrank i).1) (Q.δ zzImpl.1 l)
    rw [hvs] at hRangeNotMem
    have hd0Impl : aeval (Q.evalIff a⁻¹ zzImpl.2) (Q.δ zzImpl.1 l) ≠ 0 := by
      intro h
      have : v (z.val (aeval (Q.evalIff a⁻¹ zzImpl.2) (Q.δ zzImpl.1 l))) = 1 := by rw [hRangeNotMem]; exact hl
      rw [h, valueEqZero_2, map_zero] at this
      exact zero_ne_one this
    have hWs : ∀ i, (Q.wt i).natAbs ≤ s := by
      intro i
      by_cases h : Q.wt i = 0
      · simp [h]
      · have hd : (Q.wt i).natAbs ∣ Q.W := by
          simpa using Int.natAbs_dvd_natAbs.mpr (hQ.weights.2.1 i h)
        exact (Nat.le_of_dvd hQ.weights.1 hd).trans (by have := hQs.1; omega)
    have evalEqNatDegree : ∀ (u : Fin Q.N → X.K), (∀ i, AlgOfSize s X.τ (u i)) → ∀ i,
        AlgOfSize (G (s + 1)) X.τ (Q.evalIff a⁻¹ u i) := by
      intro u hu i
      have h := algOfSize_72 X hR (algOfSize (Nat.le_succ s) hasImpl) (algOfSize (Nat.le_succ s) (hu i))
        ha0 (-Q.wt i) (by simpa using hWs i)
      simpa [System.evalIff, inv_zpow'] using h
    have hd := algOfSize_62 X hR (Q.evalIff a⁻¹ zzImpl.2) (evalEqNatDegree _ hHroots_3) (Q.δ zzImpl.1 l) (C 1)
      (boundedDegree ((Nat.le_succ s).trans (bStrictBound_3 hG _).le) ((hQs.2 l).2 zzImpl.1).2) (boundedDegreeMvPolynomial_74 _) (by simp)
      (y := aeval (Q.evalIff a⁻¹ zzImpl.2) (Q.δ zzImpl.1 l)) (by simp)
    have hdi := algOfSize_7 X hA hd
    have h1 : s + 1 ≤ G^[1] s₂ := by have := bStrictBound_3 hG s₂; simp; omega
    have hlev : ∀ k ≤ 3, G^[k] (s + 1) ≤ G^[4] s₂ := fun k hk =>
      (powBoundInProof_173 hG hk le_rfl).trans (show G^[3] (s + 1) ≤ G^[4] s₂ from hG.1.iterate 3 h1)
    have hdim : (aeval (Q.evalIff a⁻¹ zzImpl.2) (Q.δ zzImpl.1 l))⁻¹ ∈ z.A := hmem (hlev 3 le_rfl) (by norm_num) hdi
    have subgroupInProof_13 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G' s₂ := fun k hk => xBound_27 liftInProof_39 (hlev k hk) (by norm_num)
    obtain ⟨Y, ι, x', z', b', hch, hEvalEqZero, hMapNeZeroIffDistinct, hInvZpow_7⟩ :=
      (midInProof_2 p a ha0 hp (algOfSize (bStrictBound_3 hG s).le hasImpl)).2 zzImpl hzzImpl l hd0Impl
    obtain ⟨hInvZpow_6, -, -, hCoordIdentity_2, hAlgebraMapIdentity_43, -⟩ := hch
    have hmapImpl := ((hML n X).1 Y ι hInvZpow_6).2.2.1
    have hAlgOfSizeEqBy_17 : ∀ {g : ℕ} {y : Y.K} {y' : X.K}, ι y = y' → AlgOfSize g X.τ y' → AlgOfSize g Y.τ y :=
      fun h hy => (hmapImpl _ _).1 (h ▸ hy)
    have hEvalIffIdentity_2 : ∀ i, ι (x' i) = Q.evalIff a⁻¹ x i := fun i => congrFun hCoordIdentity_2 i
    have hEvalIffIdentity_7 : ∀ i, ι (z' i) = Q.evalIff a⁻¹ zzImpl.2 i := fun i => congrFun hAlgebraMapIdentity_43 i
    have hAevalIdentity_80 : ι (aeval z' (Q.δ zzImpl.1 l))⁻¹ = (aeval (Q.evalIff a⁻¹ zzImpl.2) (Q.δ zzImpl.1 l))⁻¹ := by
      rw [map_inv₀, mvPolynomialIdentity_7, hAlgebraMapIdentity_43]
    have hMulBound_25 : Q.N + Q.N ≤ G' s₂ := by
      have := hQs.1
      have := subgroupInProof_13 0 (by norm_num)
      simp at this
      omega
    refine ⟨a, hasImpl, ⟨hAlgebraMapEqFinitePlace, (zzImpl.1, z.val ∘ zzImpl.2), by rw [idealSpan_48]; exact ⟨zzImpl, hzzImpl, rfl⟩, ?_⟩, Y, ι, Q.N + Q.N,
      Fin.append x' z', b', hInvZpow_6, ⟨hMulBound_25, ?_⟩, hEvalEqZero, ?_, hMapNeZeroIffDistinct, ?_, hAlgOfSizeEqBy_17 hMapNeZeroIffDistinct (hAlgOfSizeEqBy_2 a hasImpl), Q.N + 1,
      Fin.cons (aeval z' (Q.δ zzImpl.1 l))⁻¹ z', ⟨by have := subgroupInProof_13 0 (by norm_num); simp at this; omega, ?_⟩, ?_, hInvZpow_7⟩
    · intro p' _
      have h := hint p'
      change v (Q.evalIff (z.val a)⁻¹ (z.val ∘ zzImpl.2) p') ≤ 1 at h
      change v (z.val (zzImpl.2 p')) ≤ v (z.val a ^ Q.wt p')
      have hpos : 0 < v (z.val a ^ Q.wt p') := (AbsoluteValue.pos_iff _).2 (zpow_ne_zero _ hAlgebraMapEqFinitePlace)
      simp only [System.evalIff, Function.comp_apply, inv_zpow', map_mul, zpow_neg, map_inv₀] at h
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hAlgOfSizeEqBy_17 (hEvalIffIdentity_2 i) (algOfSize (subgroupInProof_13 1 (by norm_num)) (evalEqNatDegree x hxs i))
      · rw [Fin.append_right]
        exact hAlgOfSizeEqBy_17 (hEvalIffIdentity_7 i) (algOfSize (subgroupInProof_13 1 (by norm_num)) (evalEqNatDegree zzImpl.2 hHroots_3 i))
    · convert hValuationIff using 3
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left, hEvalIffIdentity_2, (hsx i).2]
      · simp only [Function.comp_apply, Fin.append_right, hEvalIffIdentity_7, (heightLeFinrank i).2]
    · intro h
      exact hb0Impl a ha0 (by rw [← hMapNeZeroIffDistinct, h, map_zero])
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact hAlgOfSizeEqBy_17 hAevalIdentity_80 (algOfSize (subgroupInProof_13 3 le_rfl) hdi)
      · rw [Fin.cons_succ]
        exact hAlgOfSizeEqBy_17 (hEvalIffIdentity_7 i) (algOfSize (subgroupInProof_13 1 (by norm_num)) (evalEqNatDegree zzImpl.2 hHroots_3 i))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ zzImpl.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) 0))) ≤ 1
        rw [Fin.cons_zero, hAevalIdentity_80, (eqOrNeInvZeroEq z hdm hdim hd0Impl).1, map_inv₀, hRangeNotMem, hl, inv_one]
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ zzImpl.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) i.succ))) ≤ 1
        rw [Fin.cons_succ, hEvalIffIdentity_7, (heightLeFinrank i).2]
        exact hint i
  refine ⟨fun v => differentiableOnEqExp v.1 (.inl v) ?_, fun v => ⟨differentiableOnEqExp v.1 (.inr v) (fun y hy => hy), hreg v⟩⟩
  intro y hy
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hy

end Arithmetic.MilnorWood.Cone
