module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.ValuationGrind
public import P.EllipticGaloisImages.WithoutComplexMultiplication.Field
public import P.EllipticGaloisImages.FrobeniusAtPrimes.SubLeLog
public import P.EllipticGaloisImages.ProductFormula.FinrankEqLog
public import P.EllipticGaloisImages.ProductFormula.HeightOneSpectrumDistinct
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.AlgebraMapIdentity

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace LargeGaloisImage.I
open H A
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]

def ZsImpl (p : ℕ) (τ : ℍ) : Set ℂ := {z | z ^ 3 = modularFormDiscriminant τ} ∪ {z | z ^ 2 = modularFormDiscriminant τ - 1728} ∪ (matrixInProof_32 p · τ) '' {a | a ≠ 0}

theorem polynomialNthRoots (τ : ℍ) : (ZsImpl p τ).Finite :=
  have h : ∀ (n : ℕ) (t : ℂ), {z | z ^ (n + 1) = t}.Finite := fun n t =>
    (Polynomial.nthRoots (n + 1) t).finite_toSet.subset fun _ => (Polynomial.mem_nthRoots n.succ_pos).2
  ((h 2 _).union (h 1 _)).union (Set.toFinite _)

theorem isIntegralInProof_81 {τ : ℍ} (h : IsIntegral ℚ (modularFormDiscriminant τ)) : ∀ z ∈ ZsImpl p τ, IsIntegral ℚ z := fun z hz => isAlgebraicAdjoin_2 fun O o => by
  rcases hz with (e | e) | ⟨a, ha, rfl⟩
  · exact zMemO (n := 3) (by simp) (e.out ▸ o _ h)
  · exact zMemO (n := 2) (by simp) (e.out ▸ sub_mem (o _ h) (natCast_mem O 1728))
  · exact matrixMemO_4 (o _ (by simpa using isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (6 * p)⁻¹))) (o _ h) ha

theorem coeffIffRange {F : Subfield ℂ} {τ : ℍ} (h : ZsImpl p τ ⊆ F) {Q : frameInProof} (c : WithoutComplexMultiplicationImpl Q.τ) (e : modularFormDiscriminant Q.τ = modularFormDiscriminant τ) :
    Q.c₄ ∈ F ∧ Q.c₆ ∈ F ∧ modularFormDiscriminant τ ∈ F ∧ ∀ a b, b ≠ 0 → matrixInProof_32 p a Q.τ = matrixInProof_32 p b τ → Q.x p a ∈ F := by
  have a4Impl : Q.c₄ ∈ F := h (.inl (.inl ((powIdentity_7 Q).symm.trans e)))
  have ackBound_3 : Q.c₆ ∈ F := h (.inl (.inr (e ▸ (subEqPow Q).symm)))
  refine ⟨a4Impl, ackBound_3, e ▸ powIdentity_7 Q ▸ pow_mem a4Impl 3, fun a b hb x => ?_⟩
  have powBoundInProof_3 : Q.c₄ ≠ 0 := fun z => (cardConditionCardNe c).1 (by simp [powIdentity_7, z])
  have mulLePow_4 : Q.c₆ ≠ 0 := fun z => (cardConditionCardNe c).2 (sub_eq_zero.1 (by simp [subEqPow, z]))
  have := matrixInProof_63 (N := p)
  convert div_mem (h (.inr ⟨b, hb, x.symm⟩)) (mul_mem (mul_mem (natCast_mem F (12 * p)) a4Impl) ackBound_3) using 1
  rw [toCIdentity_2]; push_cast; field_simp

theorem zeta {O : ValuationSubring ℂ} (h : O.valuation p = 1) {a b : ZMod p}
    (n : O.valuation (ZMod.stdAddChar a - ZMod.stdAddChar b) < 1) : a = b := by
  by_contra c
  have m : ∀ x : ZMod p, O.valuation (ZMod.stdAddChar x) ≤ 1 := fun x => le1Impl (zMemO (Fact.out : p.Prime).ne_zero (by
    rw [← AddChar.map_nsmul_eq_pow]; simp [one_mem]))
  have k : ∀ i : ℕ, O.valuation (ZMod.stdAddChar ((i : ZMod p) * (a - b)) - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := valuationLtOne_33 ((map_mul _ _ _).trans_le (mul_le_one' (m _) (m _))) (m (-b)) (valuationLtOne_33 (m _) (m b) ih n)
        (show O.valuation (ZMod.stdAddChar (-b) - _) < 1 by simp)
      simp only [one_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
      convert this using 4
      push_cast; ring
  have := Valuation.map_sum_lt O.valuation one_ne_zero fun (x : ZMod p) (_ : x ∈ univ) => k x.val
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero, c, h] at this

theorem valuationEqWithZero {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : x ≠ 0) : w.valuation L x = WithZero.exp (-vAdd w x) := by
  rw [vAdd, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

theorem valuationEqOne_34 (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (h : ¬F.matrixInProof_12 w ∣ n) : w.valuation L n = 1 := by
  simpa using F.valuationEqOne_11 w (mt (F.castRingHomMembership w n).1 h)

abbrev SubringLamCondition (p : ℕ) (ι : L →+* ℂ) (j j' : L) (P : frameInProof) (w : HeightOneSpectrum (𝓞 L)) (s : Finset frameInProof) (k : frameInProof → ℕ) : Prop :=
  P ∉ s ∧ Set.InjOn (fun Q : frameInProof => (Q.c₄, Q.c₆)) (insert P s : Finset frameInProof) ∧ ∀ Q ∈ s,
    vAdd w (6 * p : L) = 0 ∧ 0 ≤ vAdd w j ∧ 0 ≤ vAdd w j' ∧ 1 ≤ k Q ∧ CoreCondition ι w (k Q) Q.c₄ P.c₄ ∧
      CoreCondition ι w (k Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → CoreCondition ι w 1 (Q.x p a) (P.x p a)

theorem surjectiveIffValuation [IsGalois ℚ L] (hW : NumberFieldHeightOneSpectrum_7) (hE : Ext) (hC : ClosedConditionDimCondition_2) (Φ : polynomialInProof_2) (hp : 37 ≤ p) (ι : L →+* ℂ) {τ : ℍ} (c : WithoutComplexMultiplicationImpl τ)
    {j : L} (hj : ι j = modularFormDiscriminant τ) {T : Type} {Q : T → frameInProof} {U : T → Sub p} {j' : T → L} (hj' : ∀ t, ι (j' t) = modularFormDiscriminant (Q t).τ)
    (evalEqFderiv : ∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (modularFormDiscriminant τ) = modularFormDiscriminant (Q t).τ ∧
      (∀ a, a ≠ 0 → ρ (matrixInProof_32 p a τ) = matrixInProof_32 p (N *ᵥ a) (Q t).τ) ∧ ρ (zModStdAddChar p) = zModStdAddChar p ^ N.det.val)
    (w : HeightOneSpectrum (𝓞 L)) {y : ℕ} (ly : F.matrixInProof_12 w ^ 2 ≤ y) (h6Impl : ¬F.matrixInProof_12 w ∣ 6 * p)
    (tendstoGtAtTop : zModStdAddChar p ∈ ι.fieldRange) (r1 : ZsImpl p τ ⊆ ι.fieldRange) (r2 : ∀ t, ZsImpl p (Q t).τ ⊆ ι.fieldRange)
    (addBound : ∀ B, ZsImpl p (ofComplexInProof (F.matrixInProof_12 w) B τ) ⊆ ι.fieldRange) (ex : ∀ t X, NullCondition X τ (Q t).τ → X.det ≠ F.matrixInProof_12 w)
    (fx : ∀ ρ, ValuationCondition_2 w ρ → ρ j = j) (v0 : w.valuation L j = 1) (v1 : w.valuation L (j - 1728) = 1) :
    ∃ t s k, SubringLamCondition p ι j (j' t) (Q t) w s k ∧ (vAddRingChar w : ℝ) ≤ ∑ R ∈ s, (lo y (U t) τ R.τ * k R : ℝ) := by
  have hl := F.matrixPrime w
  obtain ⟨O, o⟩ := (hW L).2.2.2 ι w
  have lt : ∀ x, O.valuation (ι x) < 1 ↔ w.valuation L x < 1 := fun x => O.mem_nonunits_iff.symm.trans (o x).2
  have le : ∀ x z, z ≠ 0 → (O.valuation (ι x) ≤ O.valuation (ι z) ↔ w.valuation L x ≤ w.valuation L z) := fun x z h => by
    rw [← div_le_one₀ (by simpa [zero_lt_iff] using h), ← div_le_one₀ (b := w.valuation L z) (by simpa [zero_lt_iff] using h),
      ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff, (o _).1]
  have eq : ∀ x, w.valuation L x = 1 → O.valuation (ι x) = 1 := fun x h =>
    le_antisymm (le1Impl ((o x).1.2 h.le)) (not_lt.1 (mt (lt x).1 h.not_lt))
  obtain ⟨σ, f1, f2⟩ := valuationBound_3 w
  obtain ⟨ρ, hρ⟩ := (hE L ι).1 (ι.comp σ.toRingEquiv.toRingHom)
  have fr : ∀ z ∈ ι.fieldRange, z ∈ O → O.valuation (ρ z - z ^ F.matrixInProof_12 w) < 1 := by
    rintro _ ⟨x, rfl⟩ h
    simpa [hρ] using (lt _).2 (f1 x ((o x).1.1 h))
  obtain ⟨t, N, hN, e, ex', ζ⟩ := evalEqFderiv ρ
  obtain ⟨P, rfl⟩ := existsFrame_2 τ
  have v6 := valuationEqOne_34 w h6Impl
  have h : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p : ℕ)⁻¹).1.2 (by rw [map_inv₀, v6, inv_one])
  have u0 := eq _ v0
  have u1 := eq _ v1
  have primrecGtUnpair := valuationEqOne_52 (by rw [map_pow, u0, one_pow]) (fr _ ⟨_, rfl⟩ (constantCoeffIff u0.le))
  have wittVector := valuationEqOne_52 (by rw [map_pow, u1, one_pow]) (fr _ ⟨_, rfl⟩ (constantCoeffIff u1.le))
  simp only [map_sub, map_ofNat, hj, e] at u0 u1 primrecGtUnpair wittVector
  have hOMembership_6 := constantCoeffIff u0.le
  have fIff : w.valuation L (j' t) = 1 := le_antisymm ((o _).1.1 (constantCoeffIff (hj' t ▸ primrecGtUnpair.le))) (not_lt.1 fun z =>
    primrecGtUnpair.not_lt (hj' t ▸ (lt _).2 z))
  rw [powIdentity_7, map_pow, pow_eq_one_iff_left (by simp)] at u0 primrecGtUnpair
  rw [subEqPow, map_pow, pow_eq_one_iff_left (by simp)] at u1 wittVector
  have analyticAtInProof : (F.matrixInProof_12 w : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have sumSubDistribSubEqAddNegGt : N.det = F.matrixInProof_12 w := zeta (sumEqSubmodule h).2.2 (by
    have := fr _ tendstoGtAtTop (zMemO_3 (N := p) (Subring.subset_closure rfl))
    rwa [ζ, zModStdAddChar, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, nsmul_one,
      ZMod.natCast_zmod_val] at this)
  obtain ⟨S, s1, s2⟩ := detLog Φ hl h6Impl (by simpa using (lt _).2 (F.valuationLtOne_39 w)) h u0 u1 primrecGtUnpair wittVector sumSubDistribSubEqAddNegGt
    (fun a ha => ex' a ha ▸ fr _ (r1 (.inr ⟨a, ha, rfl⟩)) (matrixMemO_4 h hOMembership_6 ha))
    (by simpa [← e, ← hj, hρ] using (le _ _ analyticAtInProof).2 (f2 j v0.le fx))
  have : Nonempty frameInProof := ⟨P⟩
  choose! R X x1 x2Impl powBoundInProof_2 powBoundInProof_8 valuePos_6 powBoundAddBoundLe mulLePow_7 using fun B b => (s2 B b).2
  have ne : ∀ B ∈ S, modularFormDiscriminant (R B).τ ≠ modularFormDiscriminant (Q t).τ := fun B b z => by
    obtain ⟨g, z⟩ := (cardCondition_2.1.2 _ _).1 z
    exact ex t _ (z ▸ nullCondition_3 (nullCondition_4 g _) (x1 B b)) (by rw [det_mul, g.2, one_mul, x2Impl B b])
  have inj : ∀ B ∈ S, ∀ B' ∈ S, modularFormDiscriminant (R B).τ = modularFormDiscriminant (R B').τ → B = B' := fun B b B' b' z =>
    injectiveGtOfComplex hl c ((powBoundInProof_8 B b).symm.trans (z.trans (powBoundInProof_8 B' b')))
  have g1 := fun B b => coeffIffRange (addBound B) (D.withoutComplexMultiplication_2 c (x1 B b)) (powBoundInProof_8 B b)
  have g2 := coeffIffRange (r2 t) (D.withoutComplexMultiplication hC c e) rfl
  obtain ⟨d, hd⟩ : ∃ d : frameInProof → L, ∀ B ∈ S, ι (d (R B)) = modularFormDiscriminant (R B).τ - modularFormDiscriminant (Q t).τ :=
    ⟨fun R => Function.invFun ι (modularFormDiscriminant R.τ - modularFormDiscriminant (Q t).τ), fun B b =>
      Function.invFun_eq (sub_mem (powBoundInProof_8 B b ▸ (g1 B b).2.2.1) g2.2.2.1)⟩
  have d0 : ∀ B ∈ S, d (R B) ≠ 0 := fun B b z => ne B b (sub_eq_zero.1 (by rw [← hd B b, z, map_zero]))
  have d1 : ∀ B ∈ S, 0 < vAdd w (d (R B)) := fun B b => by
    have := (lt _).1 (hd B b ▸ powBoundInProof_8 B b ▸ (s2 B b).1)
    rwa [valuationEqWithZero (d0 B b), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at this
  have cg : ∀ B ∈ S, ∀ z z', z - z' ∈ ι.fieldRange → O.valuation (z - z') = O.valuation (modularFormDiscriminant (R B).τ - modularFormDiscriminant (Q t).τ) →
      CoreCondition ι w (vAdd w (d (R B))).toNat z z' := fun B b z z' ⟨a, ha⟩ k => ⟨a, ha, by
    rw [Int.toNat_of_nonneg (d1 B b).le, ← valuationEqWithZero (d0 B b), ← le _ _ (d0 B b), hd B b, ← k]
    exact (congrArg _ ha).le⟩
  refine ⟨t, S.image R, fun R => (vAdd w (d R)).toNat, ⟨fun z => ?_, fun a ha b hb z => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, b, z⟩ := mem_image.1 z
    exact ne B b (by rw [z])
  · have z : modularFormDiscriminant a.τ = modularFormDiscriminant b.τ := by rw [powIdentity_7, powIdentity_7, (Prod.mk.inj z).1]
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨B, x, rfl⟩ <;>      rcases hb with rfl | ⟨B', x', rfl⟩
    exacts [rfl, absurd z.symm (ne _ x'),     absurd z (ne _ x), congrArg R (inj _ x _ x' z)]
  · obtain ⟨B, b, rfl⟩ := mem_image.1 ha
    refine ⟨by simpa [vAdd] using congrArg WithZero.log v6, by simp [vAdd, v0], by simp [vAdd, fIff],
      Int.lt_toNat.2 (d1 B b), cg B b _ _ (sub_mem (g1 B b).1 g2.1) (valuePos_6 B b),
      cg B b _ _ (sub_mem (g1 B b).2.1 g2.2.1) (powBoundAddBoundLe B b), fun a ha => ?_⟩
    obtain ⟨k, a', n, z⟩ := mulLePow_7 B b a ha
    obtain ⟨x, hx⟩ := sub_mem ((g1 B b).2.2.2 a a' n z) (g2.2.2.2 a a ha rfl)
    refine ⟨x, hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have := (lt x).1 (hx ▸ k)
    rw [valuationEqWithZero x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    rw [valuationEqWithZero x0, WithZero.exp_le_exp]; omega
  · rw [prod_congr rfl fun B b => by rw [← powBoundInProof_8 B b, ← hd B b], ← map_prod, ← map_prod, ← map_natCast ι, le _ _ analyticAtInProof,
      valuationEqWithZero analyticAtInProof, valuationEqWithZero (prod_ne_zero_iff.2 d0), WithZero.exp_le_exp, neg_le_neg_iff, F.vAddIdentity_5 _ _ _ d0] at s1
    rw [sum_image fun B b B' b' z => inj B b B' b' (by rw [z])]
    refine (Int.cast_le.2 s1).trans ?_
    push_cast
    refine sum_le_sum fun B b => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (d1 B b).le]
    refine le_mul_of_one_le_left (Int.cast_nonneg (d1 B b).le) (Nat.one_le_cast.2 (nBound_17 c (x1 B b) (fun z => h6Impl ?_)
      (powBoundInProof_2 B b ▸ hN) (by omega) (by rw [x2Impl B b]; exact_mod_cast (by simpa using ly))))
    rw [← powBoundInProof_2 B b, z, det_zero, eq_comm, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hl] at sumSubDistribSubEqAddNegGt
    exact sumSubDistribSubEqAddNegGt ▸ dvd_mul_left _ _

theorem sumIdentity_161 {ι : Type} (s : Finset ι) (b : ι → HeightOneSpectrum (𝓞 L) → ℝ) (h : ∀ i ∈ s, (b i).support.Finite) :
    affineHeightLeAdd (∑ i ∈ s, b i) = ∑ i ∈ s, affineHeightLeAdd (b i) := by
  simp only [affineHeightLeAdd, Finset.sum_apply, sum_mul, ← sum_div]
  rw [finsum_sum_comm]
  exact fun i hi => (h i hi).subset fun w => left_ne_zero_of_mul

theorem maxBound_52 (x : L) : affineHeightLeAdd (fun w => max 0 (vAdd w x : ℝ)) ≤ ht x := by
  rw [affineHeightLeAdd, div_le_iff₀' (Nat.cast_pos.2 finrank_pos), show ht x = ht x⁻¹ by rw [ht, ht, Height.logHeight₁_inv],
    finrankEqLog]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => posLog_nonneg) (le_of_eq ?_)
  simp [vAdd]

end
end LargeGaloisImage.I
