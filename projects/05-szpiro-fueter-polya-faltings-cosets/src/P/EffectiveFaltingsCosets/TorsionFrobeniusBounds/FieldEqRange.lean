module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationSubring
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial Arithmetic.V.EffectiveForm

namespace NumberFieldFinrankCondition_48

section Bounds
variable {G G' : ℕ → ℕ}

theorem bStrictBound (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem powBoundInProof_6 (hG : ValuationCondition G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (bStrictBound hG _).le

theorem addLeMax (hG : ValuationCondition G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := bStrictBound hG (G^[n] b)
    omega

theorem powLeExp (hG : ValuationCondition G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem factorialLeExp (hG : ValuationCondition G) (b : ℕ) : b.factorial ≤ G b :=
  calc b.factorial ≤ b ^ b := Nat.factorial_le_pow b
    _ ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem powBoundInProof_38 (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    powBoundInProof_6 hJImpl.1 g (by have := addLeMax hJImpl.1 g 99; omega)
  have h3 : jump G g ≤ G' g := by simpa using hJImpl.2 g
  exact h2.trans h3

def mvPolynomialInProof_80 (G : ℕ → ℕ) (g : ℕ) : ℕ := (2 ^ G^[5] g).factorial

theorem mvPolynomialBound_62 (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) : mvPolynomialInProof_80 G g ≤ G' g := by
  have hG := hJImpl.1
  calc mvPolynomialInProof_80 G g ≤ G (2 ^ G^[5] g) := factorialLeExp hG _
    _ ≤ G (G (G^[5] g)) := hG.1 (powLeExp hG _)
    _ = G^[7] g := by simp only [Function.iterate_succ_apply']
    _ ≤ G' g := powBoundInProof_38 hJImpl g (by norm_num)

end Bounds

section CharZeroAlgebraicClosureCondition
variable {α K L : Type} [Field K] [Field L]

lemma aevalIdentity_333 (S : Finset α) (q : MvPolynomial (α ⊕ α) ℤ) :
    ∃ (n : ℕ) (q' : MvPolynomial α ℤ), ∀ (M : Type) [Field M] (v : α → M),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun M _ v hvImpl => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' M v hvImpl, ← hq' M v hvImpl]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun M _ v hvImpl => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' M v hvImpl]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun M _ v hvImpl => ?_⟩
        have h0 : v i ≠ 0 := (hvImpl i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' M v hvImpl, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun M _ v hvImpl => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((hvImpl i).2 h)
        simp [h0]

def elimInProof_149 (v : α → L) : α ⊕ α → L := Sum.elim v fun a => (v a)⁻¹

lemma specialisesElim_3 [Finite α] {ξ : α → K} {x : α → L} (h : Specialises ξ x)
    (hx : ∀ i, ξ i ≠ 0 ↔ x i ≠ 0) : Specialises (elimInProof_149 ξ) (elimInProof_149 x) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := aevalIdentity_333 (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx i
  rw [elimInProof_149] at hq
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  rw [elimInProof_149]
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hx i).1 hi

end CharZeroAlgebraicClosureCondition

variable {r N : ℕ}

abbrev OverSpecOpensData (r N : ℕ) := Option (Fin N) × Fin (r + 1)

abbrev applyNonneg (r N : ℕ) := Option (Fin (r + 1) ⊕ (Fin N × Fin (r + 1)))

def matrixIdentity_3 (a b : OverSpecOpensData r N) : MvPolynomial (OverSpecOpensData r N ⊕ OverSpecOpensData r N) ℤ := X (.inl a) * X (.inr b)

@[simp] lemma aevalEqMul_4 {M : Type} [Field M] (v : OverSpecOpensData r N → M) (a b : OverSpecOpensData r N) :
    aeval (elimInProof_149 v) (matrixIdentity_3 a b) = v a * (v b)⁻¹ := by
  simp [matrixIdentity_3, elimInProof_149]

def aEqEmpty {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : OverSpecOpensData r N → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def fieldEqRange (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1))
    (i : Fin N × Fin (r + 1)) : applyNonneg r N → MvPolynomial (OverSpecOpensData r N ⊕ OverSpecOpensData r N) ℤ
  | none => matrixIdentity_3 (some i.1, i.2) (some i.1, ch i)
  | some (.inl l) => matrixIdentity_3 (none, l) (none, o)
  | some (.inr k) =>
    if k ∈ S then matrixIdentity_3 (some k.1, k.2) (some k.1, ch k) * matrixIdentity_3 (some i.1, ch i) (some i.1, i.2) else 1

theorem aevalMemAdjoin_4 {K : Type} [Field K] [CharZero K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : OverSpecOpensData r N → K)
    (H : ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → IntegralAtImpl Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAtImpl Λ O fun l => ξ (some j, l))
    {o : Fin (r + 1)} {ch : Fin N × Fin (r + 1) → Fin (r + 1)} {i : Fin N × Fin (r + 1)} (ho : Λ o = ∅)
    (applyNonneg_2 : ξ (none, o) ≠ 0) (hi : i ∈ aEqEmpty Λ ξ) (hch : ∀ k ∈ aEqEmpty Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    (aeval (elimInProof_149 ξ) (fieldEqRange (aEqEmpty Λ ξ) o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (elimInProof_149 ξ) (fieldEqRange (aEqEmpty Λ ξ) o ch i b)) := by
  classical
  set S := aEqEmpty Λ ξ
  set z : applyNonneg r N → K := fun b => aeval (elimInProof_149 ξ) (fieldEqRange S o ch i b)
  set A := Algebra.adjoin ℚ (Set.range z)
  have hzAImpl : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hu : z none = ξ (some i.1, i.2) * (ξ (some i.1, ch i))⁻¹ := by simp [z, fieldEqRange]
  have hi0Impl : ξ (some i.1, i.2) ≠ 0 := hi.2
  have hc0 : ξ (some i.1, ch i) ≠ 0 := hch i hi
  have hu0 : z none ≠ 0 := by rw [hu]; exact mul_ne_zero hi0Impl (inv_ne_zero hc0)
  by_contra hnot
  let f : A.toSubring := ⟨z none, hzAImpl none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, hvImpl⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : z none * (v : K) = 1 := congrArg Subtype.val hvImpl
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, hstrictImpl, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hQ : ∀ c : ℚ, (c : K) ∈ V := fun c => by
    have := hstrictImpl (Subalgebra.algebraMap_mem A c)
    simpa using this
  have hint : IntegralAtImpl Λ V (fun l => ξ (none, l)) := by
    refine ⟨o, ho, applyNonneg_2, fun l => ?_⟩
    have := hstrictImpl (hzAImpl (some (.inl l)))
    simpa [z, fieldEqRange, div_eq_mul_inv] using this
  obtain ⟨j, o', ho', hNeInProof, hallImpl⟩ := H V hQ hint
  have hk : (j, o') ∈ S := ⟨ho', hNeInProof⟩
  have hTotalDegreeLePow : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
  have h1 : z (some (.inr (j, o'))) ∈ V := hstrictImpl (hzAImpl _)
  have h2 : ξ (some j, ch (j, o')) / ξ (some j, o') ∈ V := hallImpl _
  have h3 : (z none)⁻¹ ∈ V := by
    have e : (z none)⁻¹ = z (some (.inr (j, o'))) * (ξ (some j, ch (j, o')) / ξ (some j, o')) := by
      rw [hu]
      simp only [z, fieldEqRange, if_pos hk, map_mul, aevalEqMul_4]
      field_simp
    rw [e]
    exact mul_mem h1 h2
  have hlt : V.valuation (z none) < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hle := (V.valuation_le_one_iff _).mpr h3
  have h5 := congrArg V.valuation (mul_inv_cancel₀ hu0)
  rw [map_mul, map_one] at h5
  exact lt_irrefl _ (h5 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)

theorem cNeAlgebraMap {G : ℕ → ℕ} (hframesInProof : SizeCalculus.ModelCondition G) {E : FieldCharZeroCharZeroQuotData} {g : ℕ} (hτ : Fintype.card E.τ ≤ g)
    (hy : ∀ l, AlgOfSize g E.y (E.y l)) {q : E.K} (hq : q ∈ (⊥ : IntermediateField ℚ E.K))
    (hs : AlgOfSize g E.y q) : ∃ n : ℤ, (((2 ^ G g).factorial : ℕ) : E.K) * q = n := by
  classical
  obtain ⟨a, b, -, hb, hb0Impl, hab⟩ := hframesInProof.2.2.2.2.1 E g E.τ E.y q ⟨hτ, hτ, hy⟩ hs ((bot_le : (⊥ : IntermediateField ℚ E.K) ≤ gen E.y) hq)
  obtain ⟨q₀, rfl⟩ := IntermediateField.mem_bot.mp hq
  have aevalEqEvalEval : C q₀ * map (algebraMap ℤ ℚ) b - map (algebraMap ℤ ℚ) a = 0 := by
    apply E.indep
    simp only [map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_zero]
    rw [mul_comm, hab, sub_self]
  have hb' : b ≠ 0 := fun h => hb0Impl (by simp [h])
  obtain ⟨β, hβ⟩ := (MvPolynomial.ne_zero_iff).mp hb'
  have hcoeff : (b.coeff β : ℚ) * q₀ = a.coeff β := by
    have := MvPolynomial.eq_zero_iff.mp aevalEqEvalEval β
    simp only [coeff_sub, coeff_C_mul, coeff_map, algebraMap_int_eq, eq_intCast] at this
    linear_combination this
  have hle : (b.coeff β).natAbs ≤ 2 ^ G g :=
    (Finset.single_le_sum (f := fun a => (b.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.mpr hβ)).trans hb.2
  have hdvd : (b.coeff β).natAbs ∣ (2 ^ G g).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hβ) hle
  obtain ⟨e, he⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨e * a.coeff β, ?_⟩
  have heImpl : (((2 ^ G g).factorial : ℕ) : E.K) = ((b.coeff β * e : ℤ) : E.K) := by exact_mod_cast he
  rw [heImpl]
  have hc : ((b.coeff β : ℤ) : E.K) * ((q₀ : ℚ) : E.K) = ((a.coeff β : ℤ) : E.K) := by
    have := congrArg (algebraMap ℚ E.K) hcoeff
    simpa using this
  simp only [Int.cast_mul, eq_ratCast] at hc ⊢
  calc (b.coeff β : E.K) * e * q₀ = e * ((b.coeff β : E.K) * q₀) := by ring
    _ = e * a.coeff β := by rw [hc]

theorem aevalIdentity_384 {ι K : Type} [Field K] [CharZero K] {L : IntermediateField ℚ K} (p : MvPolynomial ι L)
    (D : ℕ) (hp : ∀ a, ∃ n : ℤ, (D : K) * (p.coeff a : K) = n) :
    ∃ p' : MvPolynomial ι ℤ, ∀ z : ι → K, aeval z p' = D * aeval z p := by
  classical
  choose n hn using hp
  refine ⟨∑ a ∈ p.support, monomial a (n a), fun z => ?_⟩
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum, algebraMap_int_eq, eq_intCast, ← hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IntermediateField.algebraMap_apply]
  ring

variable {G : ℕ → ℕ}

theorem algOfSize_79 (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) (hG : ValuationCondition G) {E : FieldCharZeroCharZeroQuotData} {g : ℕ} {ξ : OverSpecOpensData r N → E.K}
    (hF : ∀ v, AlgOfSize g E.y (ξ v)) (a b : OverSpecOpensData r N) : AlgOfSize (G (G g)) E.y (ξ a * (ξ b)⁻¹) :=
  (hA E (G g) _ _ ((hF a).mono (bStrictBound hG g).le) (SizeCalculus.AlgOfSizeNatAbsCondition.fderivIdentity hA (hF b))).2.1

theorem algOfSizeAeval_4 (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) (hG : ValuationCondition G) {E : FieldCharZeroCharZeroQuotData} {g : ℕ} {ξ : OverSpecOpensData r N → E.K}
    (hF : ∀ v, AlgOfSize g E.y (ξ v)) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1)) (b : applyNonneg r N) :
    AlgOfSize (G (G (G g))) E.y (aeval (elimInProof_149 ξ) (fieldEqRange S o ch i b)) := by
  classical
  rcases b with _ | (l | k)
  · simpa [fieldEqRange] using (algOfSize_79 hA hG hF _ _).mono (bStrictBound hG _).le
  · simpa [fieldEqRange] using (algOfSize_79 hA hG hF _ _).mono (bStrictBound hG _).le
  · by_cases hk : k ∈ S
    · simpa [fieldEqRange, hk] using (hA E _ _ _ (algOfSize_79 hA hG hF (some k.1, k.2) (some k.1, ch k))
        (algOfSize_79 hA hG hF (some i.1, ch i) (some i.1, i.2))).2.1
    · have h1 := SizeCalculus.AlgOfSizeNatAbsCondition.natAbsMvPolynomial hA (hF (none, 0)) 1 (by simp [Nat.one_le_two_pow])
      have h2 : AlgOfSize (G (G (G g))) E.y ((1 : ℤ) : E.K) :=
        h1.mono ((bStrictBound hG _).le.trans (bStrictBound hG _).le)
      simpa [fieldEqRange, hk] using h2

theorem monicEqZero (hframesInProof : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {E : FieldCharZeroCharZeroQuotData} {g : ℕ}
    {ξ : OverSpecOpensData r N → E.K} (hF : E.FamImpl g ξ) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1))
    (hu0 : aeval (elimInProof_149 ξ) (fieldEqRange S o ch i none) ≠ 0)
    (hmem : (aeval (elimInProof_149 ξ) (fieldEqRange S o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (elimInProof_149 ξ) (fieldEqRange S o ch i b))) :
    ∃ P : MvPolynomial (applyNonneg r N) ℤ, (mvPolynomialInProof_80 G g : E.K) =
      aeval (elimInProof_149 ξ) (fieldEqRange S o ch i none) *
        aeval (fun b => aeval (elimInProof_149 ξ) (fieldEqRange S o ch i b)) P := by
  classical
  set z : applyNonneg r N → E.K := fun b => aeval (elimInProof_149 ξ) (fieldEqRange S o ch i b)
  set u := z none
  have hA := hframesInProof.algOfSizeNatAbs
  set g₁ := G (G (G g))
  have hgg : g < G g := bStrictBound hG g
  have hg₁ : G g ≤ g₁ := (bStrictBound hG _).le.trans (bStrictBound hG _).le
  have hsize : ∀ b, AlgOfSize g₁ E.y (z b) := algOfSizeAeval_4 hA hG hF.2.2 S o ch i
  have hρ : AlgOfSize g₁ E.y u⁻¹ := by
    have := (algOfSize_79 hA hG hF.2.2 (some i.1, ch i) (some i.1, i.2)).mono (bStrictBound hG (G (G g))).le
    convert this using 1
    simp [u, z, fieldEqRange]
  let c : Empty → E.K := fun e => e.elim
  have hc : E.FamImpl g₁ c := ⟨hF.1.trans (hgg.le.trans hg₁), by simp, fun e => e.elim⟩
  have hcard : Fintype.card (applyNonneg r N) ≤ g₁ := by
    have h1 : Fintype.card (applyNonneg r N) = Fintype.card (OverSpecOpensData r N) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have := hF.2.1
    omega
  have iooCarrier_4 : E.FamImpl g₁ z := ⟨hF.1.trans (hgg.le.trans hg₁), hcard, hsize⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤
        (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h2 := isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K)
      (x := ⟨u⁻¹, hle hmem⟩)
    exact h2
  obtain ⟨W, hmonImpl, -, hWcImpl, hW⟩ := hframesInProof.valuationLeMul E g₁ Empty (applyNonneg r N) c z u⁻¹ hc iooCarrier_4 hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hy : ∀ l, AlgOfSize (G g₁) E.y (E.y l) := fun l =>
    ((hA E g (ξ (none, 0)) (ξ (none, 0)) (hF.2.2 _) (hF.2.2 _)).2.2.2.2.1 l).mono (hG.1 (hgg.le.trans hg₁))
  have hτ : Fintype.card E.τ ≤ G g₁ := hF.1.trans (hgg.le.trans (hg₁.trans (bStrictBound hG _).le))
  have hclImpl : ∀ k a, ∃ n : ℤ, (mvPolynomialInProof_80 G g : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have hmemImpl : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact cNeAlgebraMap hframesInProof hτ hy hmemImpl ((hWcImpl k).2 a)
  choose polynomialInProof_3 coneInProof_46 using fun k => aevalIdentity_384 (W.coeff k) (mvPolynomialInProof_80 G g) (hclImpl k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, polynomialInProof_3 k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have injRingHom : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel injRingHom]
    have hValueEqZero_27 : u ≠ 0 := hu0
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from hmonImpl.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, coneInProof_46]
  have htermImpl : ∀ k ∈ Finset.range m, u * ((mvPolynomialInProof_80 G g : E.K) * aeval z (W.coeff k) * z none ^ (m - 1 - k)) =
      (mvPolynomialInProof_80 G g : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have injRingHom : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [injRingHom, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl htermImpl, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

theorem aevalLeOne_2 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (P : MvPolynomial ι ℤ) (v : ι → F) (hvImpl : ∀ b, w (v b) ≤ 1) : w (aeval v P) ≤ 1 := by
  have := MvPolynomial.eval₂_mem (s := (CorollariesLogCotangentCondition.hCorollariesGeneratedCotangent.valuationSubringInProof_53 w).toSubring)
    (f := algebraMap ℤ F) (p := P) (v := v) (fun a _ => by rw [eq_intCast]; exact intCast_mem _ _) hvImpl
  exact this

end NumberFieldFinrankCondition_48

open NumberFieldFinrankCondition_48 in
theorem univFilter_26 : GPointConditionCondition_7 := by
  classical
  intro G G' hJImpl hT E g r N Λ ξ hF H
  have hG := hJImpl.1
  have hframesInProof : SizeCalculus.ModelCondition G := hT.1
  set Z := Finset.univ.filter fun v : OverSpecOpensData r N => ξ v ≠ 0 with hZImpl
  have hDerivativeIdentity_2 : g ≤ G' g := by simpa using powBoundInProof_38 hJImpl g (n := 0) (by norm_num)
  refine ⟨∏ v ∈ Z, X v, mvPolynomialInProof_80 G g, ?_, ?_, Nat.factorial_pos _, mvPolynomialBound_62 hJImpl g, ?_⟩
  · have hb := Bounded.inlMemInr Z (fun v => (X v : MvPolynomial (OverSpecOpensData r N) ℤ)) (g := 1) (fun v _ => boundedDegreeMvPolynomial v)
    refine hb.mono ?_
    have : Z.card ≤ g := (Finset.card_filter_le _ _).trans (by simpa using hF.2.1)
    omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hvImpl => by simpa [hZImpl] using hvImpl
  · intro F _ _ x hs hxh w hw hint
    have hxv : ∀ v, ξ v ≠ 0 ↔ x v ≠ 0 := by
      intro v
      constructor
      · intro hvImpl
        rw [map_prod] at hxh
        simpa using Finset.prod_ne_zero_iff.mp hxh v (by simp [hZImpl, hvImpl])
      · intro hxv hvImpl
        exact hxv (by simpa using hs (X v) (by simpa using hvImpl))
    obtain ⟨o, ho, hxo, hl⟩ := hint
    by_contra hno
    push_neg at hno
    have hApplyNonneg : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
        ∃ l, w (x (some k.1, k.2)) < w (x (some k.1, l)) := by
      intro k hk hNeInProof
      by_contra h
      push_neg at h
      exact hno k.1 ⟨k.2, hk, hNeInProof, h⟩
    choose! ch hch using hApplyNonneg
    have applyNonneg_2 : ξ (none, o) ≠ 0 := (hxv _).2 hxo
    set S := aEqEmpty Λ ξ with hS
    have hSLeStep : ∀ k ∈ S, Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 := fun k hk => ⟨hk.1, (hxv _).1 hk.2⟩
    have hpos : ∀ a : F, a ≠ 0 → 0 < w a := fun a ha =>
      lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr ha))
    have hAevalDistinct_16 : ∀ k ∈ S, x (some k.1, ch k) ≠ 0 := by
      intro k hk h0
      have := hch k (hSLeStep k hk).1 (hSLeStep k hk).2
      rw [h0, map_zero] at this
      exact absurd this (not_lt.mpr (apply_nonneg w _))
    have hChNonneg : ∀ k ∈ S, ξ (some k.1, ch k) ≠ 0 := fun k hk => (hxv _).2 (hAevalDistinct_16 k hk)
    obtain ⟨j₀, finiteIndexInProof_14, hONonneg_3, hneInProof, -⟩ := H ⊤ (fun _ => trivial) ⟨o, ho, applyNonneg_2, fun _ => trivial⟩
    set T := Finset.univ.filter fun k => k ∈ S with hT
    have hTne : T.Nonempty := ⟨(j₀, finiteIndexInProof_14), by simp [hT, hS, aEqEmpty, hONonneg_3, hneInProof]⟩
    obtain ⟨i, hiTImpl, hmax⟩ :=
      T.exists_max_image (fun k => w (x (some k.1, k.2) / x (some k.1, ch k))) hTne
    have hi : i ∈ S := by simpa [hT] using hiTImpl
    have hmem := aevalMemAdjoin_4 Λ ξ H ho applyNonneg_2 hi hChNonneg
    have hu0 : aeval (elimInProof_149 ξ) (fieldEqRange S o ch i none) ≠ 0 := by
      simpa [fieldEqRange] using ⟨hi.2, hChNonneg i hi⟩
    obtain ⟨P, hP⟩ := monicEqZero hframesInProof hG hF S o ch i hu0 hmem
    set Q : MvPolynomial (applyNonneg r N) ℤ := C ((mvPolynomialInProof_80 G g : ℕ) : ℤ) - X none * P with hQEqAdd
    have hQ : aeval (elimInProof_149 ξ) (bind₁ (fieldEqRange S o ch i) Q) = 0 := by
      rw [aeval_bind₁]
      simp only [hQEqAdd, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast]
      rw [← hP, sub_self]
    have hQx := specialisesElim_3 hs hxv _ hQ
    rw [aeval_bind₁] at hQx
    simp only [hQEqAdd, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast,
      sub_eq_zero] at hQx
    set z' : applyNonneg r N → F := fun b => aeval (elimInProof_149 x) (fieldEqRange S o ch i b) with hz'
    have hxi : x (some i.1, i.2) ≠ 0 := (hSLeStep i hi).2
    have hApplyNonneg_7 : x (some i.1, ch i) ≠ 0 := hAevalDistinct_16 i hi
    have hExpEqBy_6 : w (z' none) < 1 := by
      have e : z' none = x (some i.1, i.2) / x (some i.1, ch i) := by simp [hz', fieldEqRange, div_eq_mul_inv]
      rw [e, map_div₀]
      exact (div_lt_one (hpos _ hApplyNonneg_7)).mpr (hch i (hSLeStep i hi).1 hxi)
    have hz1Impl : ∀ b, w (z' b) ≤ 1 := by
      rintro (_ | (l | k))
      · exact hExpEqBy_6.le
      · have e : z' (some (.inl l)) = x (none, l) / x (none, o) := by simp [hz', fieldEqRange, div_eq_mul_inv]
        rw [e, map_div₀]
        exact div_le_one_of_le₀ (hl l) (apply_nonneg w _)
      · by_cases hk : k ∈ S
        · have e : z' (some (.inr k)) =
              (x (some k.1, k.2) / x (some k.1, ch k)) / (x (some i.1, i.2) / x (some i.1, ch i)) := by
            simp only [hz', fieldEqRange, if_pos hk, map_mul, aevalEqMul_4]
            field_simp
          rw [e, map_div₀]
          exact div_le_one_of_le₀ (hmax k (by simpa [hT] using hk)) (apply_nonneg w _)
        · simp [hz', fieldEqRange, hk]
    have hPle := aevalLeOne_2 w P z' hz1Impl
    have hlt : w (mvPolynomialInProof_80 G g : F) < 1 := by
      rw [hQx, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg w _) hPle).trans_lt hExpEqBy_6
    rw [hw] at hlt
    exact lt_irrefl _ hlt

end Corollaries.LogCotangent
