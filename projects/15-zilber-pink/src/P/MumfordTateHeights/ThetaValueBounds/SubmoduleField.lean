import P.MumfordTateHeights.ThetaValueBounds.DivNatReplicateRow
import P.SiegelModularVarieties.LieNormalizers.FinrankFinrankPos
import P.MumfordTateHeights.ThetaValueBounds.SubmoduleField2
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.AddHaarSmulImageAddLeftTheory
open MeasureTheory

section MvPolynomialCardCondition
variable {n : ℕ}

private def zMod_7 (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) := AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin n)

private lemma zModIdentity_156 (b : Fin n → ℤ) (i : Fin n) : zMod_7 n b i = (b i : ℝ) := rfl

private lemma injectiveZMod_7 : Function.Injective (zMod_7 n) := by
  intro b b' h
  funext i
  have := congrFun h i
  simpa [zModIdentity_156] using this

variable (ν : (Fin n → ℤ) → ℝ)

private lemma integralIdentityEq (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) : ν 0 = 0 := by
  have := hom 0 0
  simpa using this

private lemma valueNonneg_64 (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) (a : Fin n → ℤ) : 0 ≤ ν a := by
  have h1 := sub a (-a)
  have h2 : ν (-a) = ν a := by
    have := hom (-1) a
    rwa [neg_one_smul, Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul] at this
  rw [add_neg_cancel, integralIdentityEq ν hom] at h1
  linarith

private lemma sumBound_124 (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) {κ : Type} (s : Finset κ) (f : κ → Fin n → ℤ) :
    ν (∑ k ∈ s, f k) ≤ ∑ k ∈ s, ν (f k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [integralIdentityEq ν hom]
  · intro k s hk ih
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (sub _ _).trans (by linarith)

private lemma sqrtBound_5 (X : ℝ) (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) (he : ∀ i, ν (Pi.single i 1) ≤ X)
    (a : Fin n → ℤ) : ν a ≤ X * ∑ i, |(a i : ℝ)| := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin n → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc ν a = ν (∑ i, a i • (Pi.single i 1 : Fin n → ℤ)) := by rw [← ha]
    _ ≤ ∑ i, ν (a i • (Pi.single i 1 : Fin n → ℤ)) := sumBound_124 ν sub hom _ _
    _ = ∑ i, |(a i : ℝ)| * ν (Pi.single i 1) := by simp only [hom]
    _ ≤ ∑ i, |(a i : ℝ)| * X :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ = X * ∑ i, |(a i : ℝ)| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma sumEqZero_28 (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) {κ : Type} (s : Finset κ) (z : κ → ℤ)
    (m : κ → Fin n → ℤ) (hm : ∀ k, ν (m k) = 0) : ν (∑ k ∈ s, z k • m k) = 0 := by
  refine le_antisymm ?_ (valueNonneg_64 ν sub hom _)
  refine (sumBound_124 ν sub hom s _).trans ?_
  simp only [hom, hm, mul_zero, Finset.sum_const_zero, le_refl]

private lemma degreeEqPow (X : ℝ) (hX : 0 ≤ X) (sub : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) (he : ∀ i, ν (Pi.single i 1) ≤ X)
    (Z : Set (Fin n → ℤ)) (hZImpl : ∀ m ∈ Z, ν m = 0) (b : Fin n → ℤ) (y : Fin n → ℝ)
    (h : zMod_7 n b + y ∈ Submodule.span ℝ (zMod_7 n '' Z)) : ν b ≤ X * ∑ i, |y i| := by
  obtain ⟨N, t, g, hsum⟩ := Submodule.mem_span_set'.1 h
  have hg : ∀ k, ∃ m ∈ Z, zMod_7 n m = (g k : Fin n → ℝ) := fun k => (g k).2
  choose m realInProof_34 hm using hg
  have hcoord : ∀ i, ∑ k, t k * (m k i : ℝ) = (b i : ℝ) + y i := by
    intro i
    have := congrFun hsum i
    simpa [Finset.sum_apply, ← hm, zModIdentity_156] using this
  set C0 : ℝ := ∑ i, ∑ k, |(m k i : ℝ)| with hC0Impl
  have hSumNonnegIdentity_13 : 0 ≤ C0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have key : ∀ Q : ℕ, 0 < Q → (Q : ℝ) * ν b ≤ X * (C0 + Q * ∑ i, |y i|) := by
    intro Q hQ
    set e : Fin n → ℤ := (Q : ℤ) • b - ∑ k, ⌊(Q : ℝ) * t k⌋ • m k with measurableEquivPiFinSuccAbove
    have h1 : ν ((Q : ℤ) • b) = Q * ν b := by rw [hom]; simp
    have h2 : (Q : ℤ) • b = (∑ k, ⌊(Q : ℝ) * t k⌋ • m k) + e := by rw [measurableEquivPiFinSuccAbove]; abel
    have h3 : ν ((Q : ℤ) • b) ≤ ν e := by
      rw [h2]
      refine (sub _ _).trans ?_
      rw [sumEqZero_28 ν sub hom _ _ _ fun k => hZImpl _ (realInProof_34 k)]
      simp
    have h4 : ∀ i, |(e i : ℝ)| ≤ ∑ k, |(m k i : ℝ)| + Q * |y i| := by
      intro i
      have heiImpl : (e i : ℝ) = ∑ k, ((Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋) * (m k i : ℝ) - Q * y i := by
        have hs : ∑ k, ((Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋) * (m k i : ℝ) =
            (Q : ℝ) * ∑ k, t k * (m k i : ℝ) - ∑ k, (⌊(Q : ℝ) * t k⌋ : ℝ) * (m k i : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hs, hcoord i, measurableEquivPiFinSuccAbove]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        push_cast
        ring
      rw [heiImpl]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        have h0 : 0 ≤ (Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋ := sub_nonneg.2 (Int.floor_le _)
        have h1Impl : (Q : ℝ) * t k - ⌊(Q : ℝ) * t k⌋ ≤ 1 := by
          linarith [Int.lt_floor_add_one ((Q : ℝ) * t k)]
        rw [abs_of_nonneg h0]
        exact mul_le_of_le_one_left (abs_nonneg _) h1Impl
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h5 : ν e ≤ X * (C0 + Q * ∑ i, |y i|) := by
      refine (sqrtBound_5 ν X sub hom he e).trans (mul_le_mul_of_nonneg_left ?_ hX)
      calc ∑ i, |(e i : ℝ)| ≤ ∑ i, (∑ k, |(m k i : ℝ)| + Q * |y i|) :=
            Finset.sum_le_sum fun i _ => h4 i
        _ = C0 + Q * ∑ i, |y i| := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  by_contra hlt
  push_neg at hlt
  set d := ν b - X * ∑ i, |y i| with hd
  have hDPos : 0 < d := by linarith
  obtain ⟨Q, hQ⟩ := exists_nat_gt (X * C0 / d)
  have hQPos : 0 < Q := by
    have : (0 : ℝ) ≤ X * C0 / d := div_nonneg (mul_nonneg hX hSumNonnegIdentity_13) hDPos.le
    exact_mod_cast this.trans_lt hQ
  have hk := key Q hQPos
  have hlt2 : X * C0 < Q * d := by rwa [div_lt_iff₀ hDPos] at hQ
  nlinarith

private lemma qNeSubmodule_2 (Z : Set (Fin n → ℤ)) (a : Fin n → ℤ)
    (h : zMod_7 n a ∈ Submodule.span ℝ (zMod_7 n '' Z)) : ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ Z := by
  obtain ⟨N, t, g, hsum⟩ := Submodule.mem_span_set'.1 h
  have hg : ∀ k, ∃ m ∈ Z, zMod_7 n m = (g k : Fin n → ℝ) := fun k => (g k).2
  choose m realInProof_34 hm using hg
  have hcoord : ∀ i, ∑ k, t k * (m k i : ℝ) = (a i : ℝ) := by
    intro i
    have := congrFun hsum i
    simpa [Finset.sum_apply, ← hm, zModIdentity_156] using this
  let f : ℕ → Fin n → ℤ := fun j => (j : ℤ) • a - ∑ k, ⌊(j : ℝ) * t k⌋ • m k
  let B : Fin n → ℝ := fun i => ∑ k, |(m k i : ℝ)|
  have hf : ∀ j, f j ∈ Set.pi Set.univ (fun i => Set.Icc (-⌈B i⌉) ⌈B i⌉) := by
    intro j i _
    have hfi : (f j i : ℝ) = ∑ k, ((j : ℝ) * t k - ⌊(j : ℝ) * t k⌋) * (m k i : ℝ) := by
      have hs : ∑ k, ((j : ℝ) * t k - ⌊(j : ℝ) * t k⌋) * (m k i : ℝ) =
          (j : ℝ) * ∑ k, t k * (m k i : ℝ) - ∑ k, (⌊(j : ℝ) * t k⌋ : ℝ) * (m k i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hs, hcoord i]
      simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      push_cast
      ring
    have hb : |(f j i : ℝ)| ≤ B i := by
      rw [hfi]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      have h0 : 0 ≤ (j : ℝ) * t k - ⌊(j : ℝ) * t k⌋ := sub_nonneg.2 (Int.floor_le _)
      have h1 : (j : ℝ) * t k - ⌊(j : ℝ) * t k⌋ ≤ 1 := by
        linarith [Int.lt_floor_add_one ((j : ℝ) * t k)]
      rw [abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    have hc := Int.le_ceil (B i)
    rw [abs_le] at hb
    constructor
    · have : ((-⌈B i⌉ : ℤ) : ℝ) ≤ (f j i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (f j i : ℝ) ≤ ((⌈B i⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  have hfin : (Set.pi Set.univ (fun i : Fin n => Set.Icc (-⌈B i⌉) ⌈B i⌉)).Finite :=
    Set.Finite.pi fun i => Set.finite_Icc _ _
  obtain ⟨j1Impl, j2Impl, hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hf hfin
  refine ⟨(j2Impl : ℤ) - j1Impl, by omega, ?_⟩
  have hdiff : ((j2Impl : ℤ) - j1Impl) • a =
      (∑ k, ⌊(j2Impl : ℝ) * t k⌋ • m k) - ∑ k, ⌊(j1Impl : ℝ) * t k⌋ • m k := by
    have h' : (j2Impl : ℤ) • a - ∑ k, ⌊(j2Impl : ℝ) * t k⌋ • m k =
        (j1Impl : ℤ) • a - ∑ k, ⌊(j1Impl : ℝ) * t k⌋ • m k := heq.symm
    rw [sub_smul]
    rw [sub_eq_sub_iff_sub_eq_sub] at h'
    exact h'
  rw [hdiff]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun k _ => ?_) <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (realInProof_34 k))

private lemma coordImpl (submoduleInProof_24 : Submodule ℝ (Fin n → ℝ)) :
    ∃ s : Finset (Fin n), s.card = Module.finrank ℝ submoduleInProof_24 ∧ ∀ w ∈ submoduleInProof_24, (∀ i ∈ s, w i = 0) → w = 0 := by
  classical
  let v : Fin n → (Fin n → ℝ) ⧸ submoduleInProof_24 := fun i => submoduleInProof_24.mkQ (Pi.single i 1)
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' ℝ v
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := by
    have h1 : Set.range v = submoduleInProof_24.mkQ '' Set.range (Pi.basisFun ℝ (Fin n)) := by
      rw [← Set.range_comp]
      congr 1
      funext i
      simp [v, Pi.basisFun_apply]
    rw [h1, ← Submodule.map_span, (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.map_top,
      Submodule.range_mkQ]
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Module.finrank ℝ ((Fin n → ℝ) ⧸ submoduleInProof_24) := by
    have := linearIndependent_iff_card_eq_finrank_span.1 hli
    unfold Set.finrank at this
    rw [hspanImpl, htop, finrank_top] at this
    exact this
  have hdim : Module.finrank ℝ ((Fin n → ℝ) ⧸ submoduleInProof_24) + Module.finrank ℝ submoduleInProof_24 = n := by
    rw [Submodule.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  let C : Finset (Fin n) := Finset.univ.image a
  have hC : C.card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
  refine ⟨Cᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, hC, hcard, Fintype.card_fin]
    omega
  · intro w hw hs
    have hsupp : ∀ i, i ∉ C → w i = 0 := fun i hi => hs i (Finset.mem_compl.2 hi)
    have hw1 : w = ∑ i ∈ C, w i • (Pi.single i 1 : Fin n → ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hj
      · rfl
      · exact hsupp j hj
    have hw2Impl : w = ∑ k, w (a k) • (Pi.single (a k) 1 : Fin n → ℝ) := by
      conv_lhs => rw [hw1]
      rw [Finset.sum_image (fun x _ y _ h => ha h)]
    have h0 : ∑ k, w (a k) • v (a k) = 0 := by
      have : submoduleInProof_24.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero submoduleInProof_24).2 hw
      rw [hw2Impl, map_sum] at this
      simpa [v, map_smul] using this
    have hk : ∀ k, w (a k) = 0 := fun k =>
      (Fintype.linearIndependent_iff.1 hli) (fun k => w (a k)) h0 k
    rw [hw2Impl]
    simp [hk]

private def expIdentity (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ r}

private lemma subIff_14 {r : ℝ} {x : Fin n → ℝ} : x ∈ expIdentity n r ↔ ∀ i, |x i| ≤ r := Iff.rfl

end MvPolynomialCardCondition

open MeasureTheory Pointwise in
theorem polynomialIdentityRepeat_3 : OptimalSubvarieties.ThetaGaloisOrbits.ContainsSpecialLinearCharZero_2 := by
  intro n R₀ hB₀ β
  refine ⟨(2 * n + 4) * n, (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), ?_⟩
  clear β hB₀
  intro ν X hX sub hom he completionIdentity a ha
  classical
  set c := (2 * n + 4) * n with hc
  set Z : Set (Fin n → ℤ) := {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c} with spaceInProof_38
  refine qNeSubmodule_2 Z a ?_
  by_contra hna
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  have hXPos : (0 : ℝ) < X := by linarith
  set submoduleInProof_24 := Submodule.span ℝ (zMod_7 n '' Z) with hPolynomialGtAlgebraMap
  have hAlgebraMapEqBy : ∀ m ∈ Z ∪ {a}, ν m = 0 := by
    rintro m (hm | hm)
    · exact hm.1
    · rw [Set.mem_singleton_iff.1 hm]; exact ha
  set W := Submodule.span ℝ (zMod_7 n '' (Z ∪ {a})) with hW
  have hSubmoduleIdentity_59 : submoduleInProof_24 ≤ W := Submodule.span_mono (Set.image_mono Set.subset_union_left)
  have hWeq : W = submoduleInProof_24 ⊔ Submodule.span ℝ {zMod_7 n a} := by
    rw [hW, Set.image_union, Set.image_singleton, Submodule.span_union]
  have hva : zMod_7 n a ≠ 0 := fun h => hna (h ▸ submoduleInProof_24.zero_mem)
  have hrank : Module.finrank ℝ W = Module.finrank ℝ submoduleInProof_24 + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq submoduleInProof_24 (Submodule.span ℝ {zMod_7 n a})
    have h2 : submoduleInProof_24 ⊓ Submodule.span ℝ {zMod_7 n a} = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hx0, hx1⟩ := Submodule.mem_inf.1 hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx1
      by_cases ht : t = 0
      · simp [ht]
      · exact absurd (by simpa [ht] using submoduleInProof_24.smul_mem t⁻¹ hx0) hna
    rw [h2, finrank_bot, finrank_span_singleton hva, add_zero] at h1
    rw [hWeq]; exact h1
  set m := Module.finrank ℝ ((Fin n → ℝ) ⧸ W) with hm
  let bQ := Module.finBasisOfFinrankEq ℝ ((Fin n → ℝ) ⧸ W) hm.symm
  let ψ : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := bQ.equivFun.toLinearMap ∘ₗ W.mkQ
  have finsuppSingle_54 : ∀ x, ψ x = 0 ↔ x ∈ W := by
    intro x
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hψs : Function.Surjective ψ := bQ.equivFun.surjective.comp (Submodule.mkQ_surjective W)
  have hdim : m + (Module.finrank ℝ submoduleInProof_24 + 1) = n := by
    rw [← hrank, hm, Submodule.finrank_quotient_add_finrank, Module.finrank_fin_fun]
  have finsuppSingle_55 : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ
  set T : ℕ := ⌊(X + 1) ^ c⌋₊ with hT
  have hXc : (0 : ℝ) ≤ (X + 1) ^ c := by positivity
  have hTleImpl : (T : ℝ) ≤ (X + 1) ^ c := Nat.floor_le hXc
  have hPowEqLtFloorAddOne_2 : (X + 1) ^ c < T + 1 := Nat.lt_floor_add_one _
  let B : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) T
  have hBcard : B.card = (T + 1) ^ n := by
    show (Fintype.piFinset fun _ : Fin n => Finset.Icc (0 : ℤ) T).card = _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
  have hmemB : ∀ b ∈ B, ∀ i, 0 ≤ b i ∧ b i ≤ T := fun b hb i =>
    Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hb i)
  have hSubEqBy_5 : ∀ b ∈ B, ∀ b' ∈ B, ν (b - b') = 0 → b - b' ∈ Z := by
    intro b hb b' hb' h0
    refine ⟨h0, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hmemB b hb i
    obtain ⟨h3, h4⟩ := hmemB b' hb' i
    have hi : |(b - b') i| ≤ (T : ℤ) := by
      rw [Pi.sub_apply, abs_le]; constructor <;> omega
    have hi' : |((b - b') i : ℝ)| ≤ (T : ℝ) := by exact_mod_cast hi
    exact hi'.trans hTleImpl
  have aevalInProof_80 : ∀ b ∈ B, ∀ b' ∈ B, ∀ y : Fin n → ℝ, zMod_7 n (b - b') + y ∈ W →
      X * (X * ∑ i, |y i|) < 1 → zMod_7 n (b - b') ∈ submoduleInProof_24 := by
    intro b hb b' hb' y hy finsuppSingle_53
    have h1 := degreeEqPow ν X hClosedBallMembership sub hom he (Z ∪ {a}) hAlgebraMapEqBy (b - b') y hy
    have h2 : ν (b - b') * X < 1 := by
      calc ν (b - b') * X ≤ (X * ∑ i, |y i|) * X := mul_le_mul_of_nonneg_right h1 hClosedBallMembership
        _ = X * (X * ∑ i, |y i|) := by ring
        _ < 1 := finsuppSingle_53
    exact Submodule.subset_span (Set.mem_image_of_mem _ (hSubEqBy_5 b hb b' hb' (completionIdentity _ h2)))

  set tendstoGtAtTop := Module.finrank ℝ submoduleInProof_24 with hr0
  obtain ⟨s, hCardEqCardFilterLe_2, hs⟩ := coordImpl submoduleInProof_24
  have hCardEqCardFilterLe : (Fintype.piFinset fun _ : s => Finset.Icc (0 : ℤ) T).card = (T + 1) ^ tendstoGtAtTop := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hCardEqCardFilterLe_2,
      Int.card_Icc]
    congr 1
  have hFilterEqBy_3 : ∀ z, (B.filter fun b => ψ (zMod_7 n b) = z).card ≤ (T + 1) ^ tendstoGtAtTop := by
    intro z
    rw [← hCardEqCardFilterLe]
    refine Finset.card_le_card_of_injOn (fun b : Fin n → ℤ => fun i : s => b i) ?_ ?_
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq] at hb ⊢
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_Icc.2 (hmemB b hb.1 i)
    · intro b hb b' hb' heq
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq] at hb hb'
      have hz : ψ (zMod_7 n (b - b')) = 0 := by
        rw [map_sub, map_sub, hb.2, hb'.2, sub_self]
      have hinImpl : zMod_7 n (b - b') + 0 ∈ W := by rw [add_zero]; exact (finsuppSingle_54 _).1 hz
      have h0 := aevalInProof_80 b hb.1 b' hb'.1 0 hinImpl (by simp)
      have hzeroImpl : zMod_7 n (b - b') = 0 := hs _ h0 fun i hi => by
        have := congrFun heq ⟨i, hi⟩
        simp only at this
        simp [zModIdentity_156, this]
      have : b - b' = 0 := injectiveZMod_7 (by rw [hzeroImpl, map_zero])
      exact sub_eq_zero.1 this
  let I : Finset (Fin m → ℝ) := B.image fun b => ψ (zMod_7 n b)
  have hcountImpl : (T + 1) ^ n ≤ I.card * (T + 1) ^ tendstoGtAtTop := by
    rw [← hBcard, Finset.card_eq_sum_card_image (fun b => ψ (zMod_7 n b)) B]
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ => hFilterEqBy_3 z).trans ?_
    rw [smul_eq_mul]
  set δ : ℝ := 1 / (4 * (n + 1) * X ^ 2) with hδ
  have hValuationEqZeroLtIff : 0 < δ := by positivity
  have hXne : X ≠ 0 := hXPos.ne'
  let μ : Measure (Fin m → ℝ) := volume
  have hIsCompactEqBy_2 : ∀ r, IsCompact (expIdentity n r) := by
    intro r
    have : expIdentity n r = Set.pi Set.univ fun _ => Set.Icc (-r) r := by
      ext x; rw [subIff_14, Set.mem_univ_pi]; exact forall_congr' fun i => abs_le
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hIsCompactEqImage : ∀ r, IsCompact (ψ '' expIdentity n r) := fun r => (hIsCompactEqBy_2 r).image finsuppSingle_55
  have hExpIdentityIdentity_4 : ∀ r, 0 < r → ψ '' expIdentity n r = r • (ψ '' expIdentity n 1) := by
    intro r hr
    ext p
    simp only [Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ψ (r⁻¹ • x), ⟨r⁻¹ • x, subIff_14.2 fun i => ?_, rfl⟩, ?_⟩
      · have := subIff_14.1 hx i
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
        rw [inv_mul_le_iff₀ hr]; linarith
      · rw [← map_smul, smul_inv_smul₀ hr.ne']
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r • x, subIff_14.2 fun i => ?_, map_smul ψ r x⟩
      have := subIff_14.1 hx i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      nlinarith [abs_nonneg (x i)]
  have hExpIdentityEqBy : 0 < μ (ψ '' expIdentity n 1) := by
    have hopen : IsOpen (ψ '' {x : Fin n → ℝ | ∀ i, |x i| < 1}) := by
      apply LinearMap.isOpenMap_of_finiteDimensional ψ hψs
      have : {x : Fin n → ℝ | ∀ i, |x i| < 1} = Set.pi Set.univ fun _ => Set.Ioo (-1) 1 := by
        ext x; simp [abs_lt]
      rw [this]; exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hNeInProof : (ψ '' {x : Fin n → ℝ | ∀ i, |x i| < 1}).Nonempty := ⟨0, 0, by simp, map_zero ψ⟩
    refine lt_of_lt_of_le (hopen.measure_pos μ hNeInProof) (measure_mono ?_)
    refine Set.image_mono fun x hx => subIff_14.2 fun i => ?_
    simp only [Set.mem_setOf_eq] at hx
    exact (hx i).le
  have hExpIdentityNeMeasureLtTop : μ (ψ '' expIdentity n 1) ≠ ⊤ := (hIsCompactEqImage 1).measure_lt_top.ne
  have hExpIdentityEqENNReal : ∀ r, 0 < r → μ (ψ '' expIdentity n r) = ENNReal.ofReal (r ^ m) * μ (ψ '' expIdentity n 1) := by
    intro r hr
    rw [hExpIdentityIdentity_4 r hr, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos hr m)]
  have htrans : ∀ (z : Fin m → ℝ) (S : Set (Fin m → ℝ)), μ ((fun p => z + p) '' S) = μ S := by
    intro z S
    rw [Set.image_add_left, measure_preimage_add]
  have hmeas : ∀ z : Fin m → ℝ, MeasurableSet ((fun p => z + p) '' (ψ '' expIdentity n δ)) := fun z =>
    ((hIsCompactEqImage δ).image (continuous_const.add continuous_id)).isClosed.measurableSet
  have hdisj : (↑I : Set (Fin m → ℝ)).PairwiseDisjoint fun z => (fun p => z + p) '' (ψ '' expIdentity n δ) := by
    intro z1Impl hz1Impl z2Impl hz2 hNeInProof
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨_, ⟨x1, hx1, rfl⟩, rfl⟩ ⟨_, ⟨x2Impl, hx2, rfl⟩, heq⟩
    obtain ⟨b1Impl, hb1, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz1Impl)
    obtain ⟨b2Impl, hb2, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz2)
    apply hNeInProof
    have hW : zMod_7 n (b1Impl - b2Impl) + (x1 - x2Impl) ∈ W := by
      rw [← finsuppSingle_54]
      simp only [map_add, map_sub]
      calc ψ (zMod_7 n b1Impl) - ψ (zMod_7 n b2Impl) + (ψ x1 - ψ x2Impl)
          = (ψ (zMod_7 n b1Impl) + ψ x1) - (ψ (zMod_7 n b2Impl) + ψ x2Impl) := by abel
        _ = 0 := by rw [show ψ (zMod_7 n b2Impl) + ψ x2Impl = ψ (zMod_7 n b1Impl) + ψ x1 from heq, sub_self]
    have hsum : ∑ i, |(x1 - x2Impl) i| ≤ n * (2 * δ) := by
      calc ∑ i, |(x1 - x2Impl) i| ≤ ∑ _i : Fin n, (2 * δ) := Finset.sum_le_sum fun i _ => by
            rw [Pi.sub_apply]
            have h1 := subIff_14.1 hx1 i
            have h2 := subIff_14.1 hx2 i
            calc |x1 i - x2Impl i| ≤ |x1 i| + |x2Impl i| := abs_sub _ _
              _ ≤ 2 * δ := by linarith
        _ = n * (2 * δ) := by simp
    have hvalImpl : X * (X * (n * (2 * δ))) = n / (2 * (n + 1)) := by
      rw [hδ]; field_simp; ring
    have hlt1 : (n : ℝ) / (2 * (n + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have finsuppSingle_53 : X * (X * ∑ i, |(x1 - x2Impl) i|) < 1 := by
      calc X * (X * ∑ i, |(x1 - x2Impl) i|) ≤ X * (X * (n * (2 * δ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hClosedBallMembership) hClosedBallMembership
        _ < 1 := by rw [hvalImpl]; exact hlt1
    have hc0 := (finsuppSingle_54 _).2 (hSubmoduleIdentity_59 (aevalInProof_80 b1Impl hb1 b2Impl hb2 (x1 - x2Impl) hW finsuppSingle_53))
    rw [map_sub, map_sub, sub_eq_zero] at hc0
    exact hc0
  let c0 : Fin n → ℝ := fun _ => (T : ℝ) / 2
  have hsub : ∀ z ∈ I, (fun p => z + p) '' (ψ '' expIdentity n δ) ⊆
      (fun p => ψ c0 + p) '' (ψ '' expIdentity n ((T : ℝ) / 2 + δ)) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨ψ (zMod_7 n b - c0 + x), ⟨zMod_7 n b - c0 + x, subIff_14.2 fun i => ?_, rfl⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := hmemB b hb i
      have h1Impl : (0 : ℝ) ≤ b i := by exact_mod_cast h1
      have h2' : (b i : ℝ) ≤ T := by exact_mod_cast h2
      have hxi := abs_le.1 (subIff_14.1 hx i)
      simp only [Pi.add_apply, Pi.sub_apply, zModIdentity_156, c0]
      rw [abs_le]; constructor <;> linarith
    · simp only [map_add, map_sub]; abel
  have hineq : (I.card : ENNReal) * μ (ψ '' expIdentity n δ) ≤ μ (ψ '' expIdentity n ((T : ℝ) / 2 + δ)) := by
    calc (I.card : ENNReal) * μ (ψ '' expIdentity n δ)
        = ∑ z ∈ I, μ ((fun p => z + p) '' (ψ '' expIdentity n δ)) := by
          rw [Finset.sum_congr rfl fun z _ => htrans z _]; simp
      _ = μ (⋃ z ∈ I, (fun p => z + p) '' (ψ '' expIdentity n δ)) :=
          (measure_biUnion_finset hdisj fun z _ => hmeas z).symm
      _ ≤ μ ((fun p => ψ c0 + p) '' (ψ '' expIdentity n ((T : ℝ) / 2 + δ))) :=
          measure_mono (Set.iUnion₂_subset hsub)
      _ = μ (ψ '' expIdentity n ((T : ℝ) / 2 + δ)) := htrans _ _
  rw [hExpIdentityEqENNReal δ hValuationEqZeroLtIff, hExpIdentityEqENNReal ((T : ℝ) / 2 + δ) (by positivity), ← mul_assoc] at hineq
  have h2 := (ENNReal.mul_le_mul_iff_left hExpIdentityEqBy.ne' hExpIdentityNeMeasureLtTop).1 hineq
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hT0Impl : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hPrimeConditionBound : ((T : ℝ) + 1) ^ n ≤ (I.card : ℝ) * ((T : ℝ) + 1) ^ tendstoGtAtTop := by exact_mod_cast hcountImpl
  have hExpBound_9 : (T : ℝ) / 2 + δ ≤ ((T : ℝ) + 1) * (1 / 2 + δ) := by nlinarith
  have hA : ((T : ℝ) + 1) * δ ^ m ≤ (1 / 2 + δ) ^ m := by
    have e1 : ((T : ℝ) + 1) ^ n = ((T : ℝ) + 1) ^ (m + tendstoGtAtTop) * ((T : ℝ) + 1) := by
      rw [← pow_succ, ← hdim, add_assoc]
    have e2 : (I.card : ℝ) * δ ^ m ≤ (((T : ℝ) + 1) * (1 / 2 + δ)) ^ m :=
      h2.trans (pow_le_pow_left₀ (by positivity) hExpBound_9 m)
    have hpos : 0 < ((T : ℝ) + 1) ^ (m + tendstoGtAtTop) := by positivity
    have key : ((T : ℝ) + 1) ^ (m + tendstoGtAtTop) * (((T : ℝ) + 1) * δ ^ m) ≤
        ((T : ℝ) + 1) ^ (m + tendstoGtAtTop) * (1 / 2 + δ) ^ m := by
      calc ((T : ℝ) + 1) ^ (m + tendstoGtAtTop) * (((T : ℝ) + 1) * δ ^ m) = ((T : ℝ) + 1) ^ n * δ ^ m := by
            rw [e1]; ring
        _ ≤ (I.card : ℝ) * ((T : ℝ) + 1) ^ tendstoGtAtTop * δ ^ m :=
            mul_le_mul_of_nonneg_right hPrimeConditionBound (by positivity)
        _ = ((I.card : ℝ) * δ ^ m) * ((T : ℝ) + 1) ^ tendstoGtAtTop := by ring
        _ ≤ (((T : ℝ) + 1) * (1 / 2 + δ)) ^ m * ((T : ℝ) + 1) ^ tendstoGtAtTop :=
            mul_le_mul_of_nonneg_right e2 (by positivity)
        _ = ((T : ℝ) + 1) ^ (m + tendstoGtAtTop) * (1 / 2 + δ) ^ m := by rw [mul_pow, pow_add]; ring
    exact le_of_mul_le_mul_left key hpos
  have hB : (T : ℝ) + 1 ≤ (2 * (n + 1) * X ^ 2 + 1) ^ m := by
    have hq : (1 / 2 + δ) / δ = 2 * (n + 1) * X ^ 2 + 1 := by
      rw [hδ]; field_simp; ring
    rw [← hq, div_pow, le_div_iff₀ (by positivity)]
    exact hA
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA1 : (1 : ℝ) ≤ 2 * (n + 1) * X ^ 2 + 1 := by nlinarith
  have hmn : m ≤ n := by omega
  have hFinrankIdentity_5 : (2 * (n + 1) * X ^ 2 + 1 : ℝ) ≤ (X + 1) ^ (2 * n + 4) := by
    have h1 : (2 * (n + 1) * X ^ 2 + 1 : ℝ) ≤ (2 * n + 3) * (X + 1) ^ 2 := by
      nlinarith [mul_nonneg hn0Impl hClosedBallMembership]
    have h2n : 2 * n + 2 < 2 ^ (2 * n + 2) := Nat.lt_two_pow_self
    have h2 : ((2 * n + 3 : ℕ) : ℝ) ≤ ((2 ^ (2 * n + 2) : ℕ) : ℝ) := by exact_mod_cast h2n
    have h3 : (2 : ℝ) ^ (2 * n + 2) ≤ (X + 1) ^ (2 * n + 2) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    push_cast at h2
    calc (2 * (n + 1) * X ^ 2 + 1 : ℝ) ≤ (2 * n + 3) * (X + 1) ^ 2 := h1
      _ ≤ (X + 1) ^ (2 * n + 2) * (X + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (X + 1) ^ (2 * n + 4) := by rw [← pow_add]
  have hfin : (2 * (n + 1) * X ^ 2 + 1 : ℝ) ^ m ≤ (X + 1) ^ c := by
    calc (2 * (n + 1) * X ^ 2 + 1 : ℝ) ^ m ≤ (2 * (n + 1) * X ^ 2 + 1 : ℝ) ^ n :=
          pow_le_pow_right₀ hA1 hmn
      _ ≤ ((X + 1) ^ (2 * n + 4)) ^ n := pow_le_pow_left₀ (by positivity) hFinrankIdentity_5 n
      _ = (X + 1) ^ c := by rw [← pow_mul, hc]
  linarith


end OptimalSubvarieties.AddHaarSmulImageAddLeftTheory

section
namespace OptimalSubvarieties.PolynomialEvalCondition
open NumberField OptimalSubvarieties.PolynomialEvalCondition.TracePowCardProdXAddCEqSumEsymmTheory
theorem leRflFinrank : OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldHeightCondition_12 := by
  refine ⟨5, le_rfl, ?_⟩
  intro k _ x hx0 hL
  set d := Module.finrank ℚ k with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  have hdd : 24 * d ^ 2 ≤ (d + 2) ^ 5 := by
    have a1 : 27 ≤ (d + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (d + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have a2 : d ^ 2 ≤ (d + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 24 * d ^ 2 ≤ (d + 2) ^ 3 * (d + 2) ^ 2 := Nat.mul_le_mul (by omega) a2
      _ = (d + 2) ^ 5 := by ring
  have hPowIdentity_254 : (24 : ℝ) * (d : ℝ) ^ 2 ≤ ((d : ℝ) + 2) ^ 5 := by exact_mod_cast hdd
  have hLNonneg : 0 ≤ Height.logHeight₁ x := Height.zero_le_logHeight₁ x
  have M1Impl : 1 ≤ Height.mulHeight₁ x := by
    rw [NumberField.mulHeight₁_eq]
    exact one_le_mul_of_one_le_of_one_le (oneLeInfinitePlace x) (oneLeFinitePlace x hx0)
  have hM : Height.mulHeight₁ x = Real.exp (Height.logHeight₁ x) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log (by linarith)]
  have finsuppSingle_53 : ∀ n : ℕ, n ≤ 12 * d ^ 2 → Height.mulHeight₁ x ^ n ≤ Real.exp (1 / 2) := by
    intro n hn
    rw [hM, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hnR : (n : ℝ) ≤ 12 * (d : ℝ) ^ 2 := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hnR hLNonneg, mul_le_mul_of_nonneg_right hPowIdentity_254 hLNonneg]
  have hExpEqBy_61 : Real.exp (1 / 2) < 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  have hM2 : Height.mulHeight₁ x < 2 := by
    have := finsuppSingle_53 1 (by nlinarith)
    rw [pow_one] at this
    linarith
  obtain ⟨X, hX⟩ := xMemAlgebraMap_2 x (oneBound_156 x hx0 hM2)
  have house : ∀ σ : k →ₐ[ℚ] ℂ, ‖σ x‖ ≤ Height.mulHeight₁ x := fun σ => normLeHeight x hx0 σ.toRingHom
  have hT : ∀ n : ℕ, ((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℂ) = ∑ σ : k →ₐ[ℚ] ℂ, σ x ^ n := by
    intro n
    have h1 := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x ^ n)
    have h2 := Algebra.coe_trace_int (X ^ n)
    have h3 : ((X ^ n : 𝓞 k) : k) = x ^ n := by
      rw [← hX, ← map_pow]
    rw [h3] at h2
    rw [← h2, map_intCast] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun σ _ => map_pow σ x n
  have hcard : Fintype.card (k →ₐ[ℚ] ℂ) = d := AlgHom.card ℚ k ℂ
  have hEqInProof_35 : ∀ n : ℕ, n ≤ 12 * d ^ 2 → |((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℝ)| < 2 * d := by
    intro n hn
    have e1 : |((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℝ)| = ‖((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℂ)‖ :=
      (Complex.norm_intCast _).symm
    have inrGt : (1 : ℝ) ≤ d := by exact_mod_cast d1
    rw [e1, hT]
    calc ‖∑ σ : k →ₐ[ℚ] ℂ, σ x ^ n‖ ≤ ∑ σ : k →ₐ[ℚ] ℂ, ‖σ x ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ σ : k →ₐ[ℚ] ℂ, Height.mulHeight₁ x ^ n := Finset.sum_le_sum fun σ _ => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (house σ) n
      _ = d * Height.mulHeight₁ x ^ n := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ d * Real.exp (1 / 2) := mul_le_mul_of_nonneg_left (finsuppSingle_53 n hn) (by linarith)
      _ < 2 * d := by nlinarith
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * d) (by omega)
  haveI := Fact.mk hp
  have heq : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) = Algebra.trace ℤ (𝓞 k) (X ^ m) := by
    intro m hm1 hmdImpl
    have hf := traceIdentity_31 (K := k) p (X ^ m)
    rw [← pow_mul] at hf
    have hRangeNotMem := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hf
    have hb1 := hEqInProof_35 (m * p) (by nlinarith)
    have hb2 := hEqInProof_35 m (by nlinarith)
    have hValueEqZero_17 : (6 : ℝ) * d < p := by exact_mod_cast hp1
    have hlt : |Algebra.trace ℤ (𝓞 k) (X ^ m) - Algebra.trace ℤ (𝓞 k) (X ^ (m * p))| < (p : ℤ) := by
      have : |((Algebra.trace ℤ (𝓞 k) (X ^ m) - Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) : ℤ) : ℝ)| < (p : ℝ) := by
        push_cast
        calc _ ≤ |((Algebra.trace ℤ (𝓞 k) (X ^ m) : ℤ) : ℝ)| +
              |((Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) : ℤ) : ℝ)| := abs_sub _ _
          _ < 2 * d + 2 * d := add_lt_add hb2 hb1
          _ ≤ p := by linarith
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd hRangeNotMem hlt
    linarith
  have hclImpl : ∀ τ : k →ₐ[ℚ] ℂ, ∃ σ : k →ₐ[ℚ] ℂ, τ x ^ p = σ x := by
    intro τ
    refine factorialMemV (fun σ : k →ₐ[ℚ] ℂ => σ x) (fun σ => σ x ^ p) (fun m hm1 hm2Impl => ?_) τ
    rw [hcard] at hm2Impl
    show ∑ σ : k →ₐ[ℚ] ℂ, σ x ^ m = ∑ σ : k →ₐ[ℚ] ℂ, (σ x ^ p) ^ m
    rw [← hT m]
    simp_rw [← pow_mul]
    rw [mul_comm p m, ← hT (m * p), heq m hm1 hm2Impl]
  have hColMembership : ∀ j : ℕ, ∃ σ : k →ₐ[ℚ] ℂ, (x : ℂ) ^ (p ^ j) = σ x := by
    intro j
    induction j with
    | zero => exact ⟨k.val, by simp⟩
    | succ j ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨τ, hτ⟩ := hclImpl σ
      exact ⟨τ, by rw [pow_succ, pow_mul, hσ, hτ]⟩
  choose F hF using hColMembership
  obtain ⟨i, j, hij, hDualNumberIdentity⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hxx : (x : ℂ) ^ (p ^ i) = (x : ℂ) ^ (p ^ j) := by rw [hF i, hF j, hDualNumberIdentity]
  have hPointSubmoduleEqSmulEqZero : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have key : ∀ a b : ℕ, a < b → (x : ℂ) ^ (p ^ a) = (x : ℂ) ^ (p ^ b) → ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
    intro a b hab he
    have hlt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp.one_lt hab
    refine ⟨p ^ b - p ^ a, by omega, ?_⟩
    have h1 : (x : ℂ) ^ (p ^ a) * (x : ℂ) ^ (p ^ b - p ^ a) = (x : ℂ) ^ (p ^ a) * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, he]
    have h2 := mul_left_cancel₀ (pow_ne_zero _ hPointSubmoduleEqSmulEqZero) h1
    exact_mod_cast h2
  obtain ⟨N, inlInr, hxNImpl⟩ : ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hxx
    · exact key j i h hxx.symm
  have hfo : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨N, inlInr, hxNImpl⟩
  have he0 : 0 < orderOf x := hfo.orderOf_pos
  have coeffInProof_52 : (orderOf x).totient ≤ d := by
    have := Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf x) he0
    rw [← Polynomial.natDegree_cyclotomic (orderOf x) ℚ, this]
    exact minpoly.natDegree_le x
  refine ⟨orderOf x, he0, ?_, pow_orderOf_eq_one x⟩
  have h1 := (nLeTotient _ he0).1
  have h2 : (orderOf x).totient ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left coeffInProof_52 2
  omega
end OptimalSubvarieties.PolynomialEvalCondition
end
section
namespace OptimalSubvarieties.NumberFieldFinrankCondition_78
open Matrix Complex OptimalSubvarieties.ThetaGaloisOrbits OptimalSubvarieties.ThetaValueBounds
theorem submoduleField_10 : submoduleField → ContainsSpecialLinearNumberField_4 := by
  intro h0 r R₀ hB₀ β
  obtain ⟨matrixInProof_11, hAevalEqDFunLike, hR⟩ := AddHaarSmulImageAddLeftTheory.polynomialIdentityRepeat_3 r R₀ hB₀ β
  obtain ⟨continuousGtFderiv, hCardEqPolynomialIdentity, hD⟩ := PolynomialEvalCondition.leRflFinrank
  replace hCardEqPolynomialIdentity : continuousGtFderiv ≤ R₀ := hCardEqPolynomialIdentity.trans (le_trans (by norm_num) hB₀)
  refine ⟨(5 + continuousGtFderiv) * matrixInProof_11 + continuousGtFderiv, (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), ?_⟩
  clear β hAevalEqDFunLike hCardEqPolynomialIdentity hB₀
  intro k _ X z hX hz
  have hd1Impl : (1 : ℝ) ≤ Module.finrank ℚ k := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    exact_mod_cast this
  have hX1 : 1 ≤ X := hd1Impl.trans hX
  have hX2 : (1 : ℝ) ≤ X + 2 := by linarith
  let β : Fin r → k := fun j => ⟨SiegelModularVarieties.ex (z j), (hz j).1⟩
  have filterInProof_54 : ∀ j, β j ≠ 0 := fun j h => by
    have h' : ((β j : k) : ℂ) = 0 := by rw [h]; rfl
    exact Complex.exp_ne_zero _ h'
  let pr : (Fin r → ℤ) → k := fun a => ∏ j, β j ^ a j
  let ν : (Fin r → ℤ) → ℝ := fun a => Height.logHeight₁ (pr a)
  have hPrNePolynomial : ∀ a, pr a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (filterInProof_54 j)
  have realInProof_32 : ∀ a, 0 ≤ ν a := fun a => Height.zero_le_logHeight₁ _
  have hMatrixIdentity_49 : ∀ a (e : ℕ), (((pr a) ^ e : k) : ℂ) =
      Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (a j : ℂ))) := by
    intro a e
    have h1 : (((pr a) ^ e : k) : ℂ) = (∏ j, SiegelModularVarieties.ex (z j) ^ a j) ^ e := by
      have h2 := map_pow k.val (pr a) e
      simp only [IntermediateField.coe_val] at h2
      rw [h2]
      congr 1
      have h3 := map_prod k.val (fun j => β j ^ a j) Finset.univ
      simp only [IntermediateField.coe_val, map_zpow₀] at h3
      exact h3
    rw [h1]
    simp only [SiegelModularVarieties.ex, ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ b (e : ℕ), pr b ^ e = 1 ↔ ∃ a : ℤ, (e : ℂ) * ∑ j, z j * (b j : ℂ) = a := by
    intro b e
    have key : pr b ^ e = 1 ↔ Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (b j : ℂ))) = 1 := by
      rw [← hMatrixIdentity_49 b e]
      exact ⟨fun h => by simp [h], fun h => Subtype.val_injective (h.trans (show (1 : ℂ) = ((1 : k) : ℂ) from rfl))⟩
    rw [key, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      rw [mul_comm] at hm
      exact hm
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
  set X' : ℝ := (X + 2) ^ (4 + continuousGtFderiv) with hX'
  have hHXIdentity : 1 ≤ X' := one_le_pow₀ hX2
  have hAddEqMul_7 : ∀ a b, pr (a + b) = pr a * pr b := fun a b => by
    simp only [pr, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (filterInProof_54 j) _ _
  have hsub : ∀ a b, ν (a + b) ≤ ν a + ν b := fun a b => by
    show Height.logHeight₁ (pr (a + b)) ≤ Height.logHeight₁ (pr a) + Height.logHeight₁ (pr b)
    rw [hAddEqMul_7]
    exact Height.logHeight₁_mul_le _ _
  have hhom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a := fun t a => by
    show Height.logHeight₁ (pr (t • a)) = |(t : ℝ)| * Height.logHeight₁ (pr a)
    have e : pr (t • a) = pr a ^ t := by
      simp only [pr, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, _root_.zpow_mul]
    rw [e, heightIdentity_16]
  have hsingImpl : ∀ i, ν (Pi.single i 1) ≤ X' := fun i => by
    have e : pr (Pi.single i 1) = β i := by
      simp only [pr]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    show Height.logHeight₁ (pr (Pi.single i 1)) ≤ X'
    rw [e]
    have h1 := heightLeFinrank_9 h0 (β i) X (hz i).2
    have h2 : 4 * X * Module.finrank ℚ k ≤ 4 * X * X :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : 4 * X * X ≤ (X + 2) ^ 2 * (X + 2) ^ 2 := by
      rw [show 4 * X * X = 4 * (X * X) by ring]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h4 : (X + 2) ^ 2 * (X + 2) ^ 2 ≤ X' := by
      rw [← pow_add, hX']
      exact pow_le_pow_right₀ hX2 (by omega)
    linarith
  have cardInProof_132 : ((Module.finrank ℚ k : ℝ) + 2) ^ continuousGtFderiv ≤ X' :=
    (pow_le_pow_left₀ (by positivity) (by linarith) continuousGtFderiv).trans (pow_le_pow_right₀ hX2 (by omega))
  have hMatrixBound : ∀ a, ν a * X' < 1 → ν a = 0 := fun a h => by
    obtain ⟨e, he0, -, he⟩ := hD k (pr a) (hPrNePolynomial a) (by
      have := mul_le_mul_of_nonneg_left cardInProof_132 (realInProof_32 a)
      push_cast at this ⊢
      exact lt_of_le_of_lt this h)
    exact heightEqZero_2 he0.ne' he
  have hHahnSeriesIdentity : (X' + 1) ^ matrixInProof_11 ≤ (X + 2) ^ ((5 + continuousGtFderiv) * matrixInProof_11 + continuousGtFderiv) := by
    have a1 : X' + 1 ≤ (X + 2) ^ (5 + continuousGtFderiv) := by
      have : (X + 2) ^ (5 + continuousGtFderiv) = X' * (X + 2) := by
        rw [hX']
        ring
      rw [this]
      nlinarith
    calc (X' + 1) ^ matrixInProof_11 ≤ ((X + 2) ^ (5 + continuousGtFderiv)) ^ matrixInProof_11 := pow_le_pow_left₀ (by linarith) a1 matrixInProof_11
      _ = (X + 2) ^ ((5 + continuousGtFderiv) * matrixInProof_11) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hX2 (Nat.le_add_right _ _)
  intro n hn
  have hn0Impl : ν n = 0 := by
    obtain ⟨e, a, he, hSingleIdentityDivisibility⟩ := hn
    have h1 := congrFun hSingleIdentityDivisibility ()
    simp only [Pi.smul_apply, nsmul_eq_mul] at h1
    exact heightEqZero_2 he.ne' ((hA n e).2 ⟨a (), h1⟩)
  obtain ⟨q, hq, hmem⟩ := hR ν X' hHXIdentity hsub hhom hsingImpl hMatrixBound n hn0Impl
  refine ⟨q, hq, Submodule.span_mono ?_ hmem⟩
  rintro b ⟨hb0Impl, hbbImpl⟩
  refine ⟨fun j => (hbbImpl j).trans hHahnSeriesIdentity, ?_⟩
  obtain ⟨e, he0, getDInProof_2, he⟩ := hD k (pr b) (hPrNePolynomial b) (by
    rw [show Height.logHeight₁ (pr b) = 0 from hb0Impl, zero_mul]
    exact one_pos)
  obtain ⟨m, hm⟩ := (hA b e).1 he
  refine ⟨e, fun _ => m, he0, ?_, ?_⟩
  · have h1 : (e : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + 2) ^ continuousGtFderiv := by exact_mod_cast getDInProof_2
    exact h1.trans ((pow_le_pow_left₀ (by positivity) (by linarith)     continuousGtFderiv).trans
      (pow_le_pow_right₀ hX2 (Nat.le_add_left _ _)))
  · funext u
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact hm
end OptimalSubvarieties.NumberFieldFinrankCondition_78
end
