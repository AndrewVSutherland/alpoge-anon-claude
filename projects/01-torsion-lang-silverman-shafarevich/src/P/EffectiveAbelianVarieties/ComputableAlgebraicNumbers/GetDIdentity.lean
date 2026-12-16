import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.TowerConst
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.DerivationIntermediateFieldCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField IntermediateField AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

variable {L : snocLast} [NumberField L] {p n : ℕ}

private theorem oneLeRingOfIntegers [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L) (ι : AlgebraicNumbers →+* PadicAlgCl p) {γ : RingAut AlgebraicNumbers}
    {z : AlgebraicNumbers} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ := oneLeNorm_3 (asIdealIdeal h) (ι.comp ((γ : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap L AlgebraicNumbers)))
    (ι.comp (algebraMap L AlgebraicNumbers)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) AlgebraicNumbers
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (normLeC_3 ((ι.comp ((γ : AlgebraicNumbers →+* AlgebraicNumbers).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem numberFieldDiscrDivisibility : NumberFieldPrimeCondition_4 := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : snocLast) := {}
    refine BotLtDvdMulTheory.discrDivisibility_2 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz => h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((AllData.RankMatrixCondition.valuationIff_4 ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ AlgebraicNumbers), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := oneLeRingOfIntegers (h p hp.out hn) ι hz ne
  exact hi.not_gt (by simpa using f _ (natAbsIsNonarchimedean (ι.comp (algebraMap L AlgebraicNumbers)) _))

private theorem sIdentity_4 [hp : Fact p.Prime] (h : (p : ℤ) ∣ discr L) : ∃ (x y : 𝓞 L) (k : ℕ)
    (ι : L →+* PadicAlgCl p), y * p = x ^ (k + 1) ∧ ‖(p : PadicAlgCl p)‖ < ‖ι x‖ := by
  by_contra! c
  have hu : AlgebraicNumberSetting.PadicAlgClCondition_2 L p := fun ι z hz => by
    have le : (Ideal.span {(p : 𝓞 L)}).radical ≤ (isPrimeIffEval ι).asIdeal := (isPrimeIffEval ι).isPrime.isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ((asIdealIff_3 ι).2 dvd_rfl))
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := SetLike.not_le_iff_exists.1 fun s : (Ideal.span {(p : 𝓞 L)}).radical ≤
        (isPrimeIffEval ι).asIdeal ^ 2 => by
      obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 s
      have I₀ : I ≠ 0 := by
        rintro rfl
        simpa [hp.out.ne_zero] using Ideal.le_radical.trans hI.le
      have : (isPrimeIffEval ι).asIdeal * I ≤ (isPrimeIffEval ι).asIdeal ^ 2 * I := hI ▸ fun a ha => Ideal.mem_radical_of_pow_mem
        (hI ▸ Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (mul_pow _ I 2 ▸ Ideal.pow_mem_pow ha 2))
      rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right I₀, sq] at this
      exact (isPrimeIffEval ι).irreducible.not_isUnit ((isPrimeIffEval ι).irreducible.squarefree _ this)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.pow_mem_of_pow_mem _ hk k.le_succ)
    have valuationIdentity_2 := valuationEqExp_3 (le ⟨k, hk⟩) hx
    have lt : ‖ι x‖ < 1 := le ⟨k, hk⟩
    have pos : 0 < ‖ι x‖ := norm_pos_iff.2 fun e => hx (by
      rw [map_eq_zero, RingOfIntegers.coe_eq_zero_iff] at e
      exact e ▸ zero_mem _)
    have e := normEqLog_2 ι valuationIdentity_2 (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : L) ≠ 0)
    rw [map_natCast] at e
    have up : ‖(p : PadicAlgCl p)‖ ≤ ‖ι x‖ := e.trans_le ((zpow_le_zpow_right_of_le_one₀ pos lt.le
      ((zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 (e ▸ padicAlgClIff.2 dvd_rfl))).trans_eq (zpow_one _))
    exact ⟨_, by rw [normEqLog_2 ι valuationIdentity_2 hz, le_antisymm (c x y k ι hy) up, padicAlgClIdentity, inv_zpow']⟩
  have h2 := oneLeFinrank_2 le_rfl (oneLeNorm_3 hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (padicAlgClIff.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

private theorem discrDivisibility_6 {z : AlgebraicNumbers} [NumberField ℚ⟮z⟯] :
    PrimeAlgebraicNumbersCondition_2 n z ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr ℚ⟮z⟯ :=
  Iff.trans ⟨fun h x hx p hp ι γ hn f => ComputableAlgebraicNumbers.affineHeightIdeal.genIff_2.2 (@h p hp ι γ hn f) x hx,
    fun h => h z (mem_adjoin_simple_self ℚ z)⟩ (numberFieldDiscrDivisibility _ n)

private theorem instNumberField (z : AlgebraicNumbers) : NumberField ℚ⟮z⟯ :=
  have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  {}

private theorem algebraicNumbersIff_5 {z : AlgebraicNumbers} : PrimeAlgebraicNumbersCondition_2 n z ↔ ∃ l : List AlgebraicNumbers,
    (∀ x ∈ l, ContDiffOnContinuousOnCondition n x {w | w ∈ [1]}) ∧
      ∀ γ : RingAut AlgebraicNumbers, γ z = z ∨ ContDiffOnContinuousOnCondition n 1 {w | w ∈ l.map fun x => γ x - x} := by
  have := instNumberField z
  refine ⟨fun h => ⟨Finset.univ.toList.map fun i => (RingOfIntegers.basis ℚ⟮z⟯ i : ℚ⟮z⟯), fun x hx p _ ι _ => ?_,
    fun γ => or_iff_not_imp_left.2 fun ne p hp ι hn => ?_⟩, fun ⟨l, int, h⟩ p _ ι γ hn f =>
      (h γ).resolve_right fun d => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨1, by simp, one_ne_zero, by simpa using natAbsIsNonarchimedean (ι.comp (algebraMap ℚ⟮z⟯ AlgebraicNumbers)) _⟩
  · obtain ⟨i, hi⟩ := oneLeRingOfIntegers (discrDivisibility_6.1 h p hp.out hn) ι (mem_adjoin_simple_self ℚ z) ne
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))),
      fun e => hi.not_gt (by simp [e]), by rwa [map_one, norm_one]⟩
  obtain ⟨_, m, -, le⟩ := d p ι hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact le.not_gt (by simpa using f x (by simpa using int x hx p ι hn))

private theorem algebraicNumbersIff_6 {z : AlgebraicNumbers} : ¬ PrimeAlgebraicNumbersCondition_2 n z ↔ ∃ w : AlgebraicNumbers × ℕ × ℕ, w.2.1.Prime ∧
    w.1 ∈ ℚ⟮z⟯ ∧ ContDiffOnContinuousOnCondition n (w.1 ^ (w.2.2 + 1)) {v | v ∈ [(w.2.1 : AlgebraicNumbers)]} ∧
      ¬ ContDiffOnContinuousOnCondition n w.1 {v | v ∈ [(w.2.1 : AlgebraicNumbers)]} := by
  have := instNumberField z
  rw [discrDivisibility_6]
  refine ⟨fun h => ?_, fun ⟨⟨x, p, k⟩, hp, hx, d, d'⟩ h => d' fun q hq ι hn =>
    ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩⟩
  · push Not at h
    obtain ⟨p, hp, hn, h⟩ := h
    have := Fact.mk hp
    obtain ⟨x, y, k, ι, e, lt⟩ := sIdentity_4 h
    refine ⟨⟨(x : ℚ⟮z⟯), p, k⟩, hp, Subtype.prop _, fun q _ τ _ =>
      ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩, fun d => ?_⟩
    · have := congrArg (algebraMap _ AlgebraicNumbers) e
      rw [map_mul, map_pow, map_natCast] at this
      refine (congrArg (‖τ ·‖) this).ge.trans ?_
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (natAbsIsNonarchimedean (τ.comp (algebraMap ℚ⟮z⟯ AlgebraicNumbers)) y)
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic ℚ⟮z⟯ AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let τ : AlgebraicNumbers →ₐ[ℚ⟮z⟯] PadicAlgCl p := IsAlgClosed.lift
    obtain ⟨_, m, -, le⟩ := d p τ.toRingHom hn
    rw [List.mem_singleton.1 m, map_natCast] at le
    exact lt.not_ge ((congrArg norm (τ.commutes _)).ge.trans le)
  obtain ⟨_, m, -, le⟩ := d q ι hn
  rw [List.mem_singleton.1 m, map_pow, norm_pow, map_natCast] at le
  rw [map_natCast]
  by_cases c : q ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.out hp).1 c
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    obtain ⟨a, ha⟩ := asIdealIdeal (h q hp hn) (ι.comp (algebraMap ℚ⟮z⟯ AlgebraicNumbers)) ⟨x, hx⟩ (mt Subtype.ext_iff.1 x₀)
    have lt := (pow_lt_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1 (le.trans_lt (padicAlgClIff.2 c))
    rw [show ‖ι x‖ = _ from ha] at lt ⊢
    rw [padicAlgClIdentity, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ pStrictBound.le (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ pStrictBound).1 lt))
  exact ((pow_le_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1
    (le.trans (IsUltrametricDist.norm_natCast_le_one _ _))).trans (not_lt.1 (mt padicAlgClIff.1 c))

open ComputableAlgebraicNumbers.affineHeightIdeal

attribute [local irreducible] Computable ComputablePred REPred ContDiffOnContinuousOnCondition PrimeAlgebraicNumbersCondition_2 submoduleFrame_4

variable [Primcodable AlgebraicNumbers]
  (existsDominatesLocalRing : ComputablePred fun x : ℕ × AlgebraicNumbers × List AlgebraicNumbers => ContDiffOnContinuousOnCondition x.1 x.2.1 {z | z ∈ x.2.2})
include existsDominatesLocalRing

private theorem computablePredGt_19 {α : Type} [Primcodable α] {f : α → ℕ} {u : α → AlgebraicNumbers} {l : α → List AlgebraicNumbers}
    (hf : Computable f) (hu : Computable u) (hl : Computable l) :
    ComputablePred fun a => ContDiffOnContinuousOnCondition (f a) (u a) {z | z ∈ l a} :=
  (computablePredGt existsDominatesLocalRing (hf.pair (hu.pair hl))).of_eq fun _ => Iff.rfl

section
variable [PrimcodableAlgebraicNumbersClass]

private theorem computablePredEqSubmoduleFrame {I : List AlgebraicNumbers × List AlgebraicNumbers → List (List AlgebraicNumbers)} (hI : Computable I) :
    ComputablePred fun a : (ℕ × AlgebraicNumbers) × List AlgebraicNumbers => (∀ x ∈ a.2, ContDiffOnContinuousOnCondition a.1.1 x {w | w ∈ [1]}) ∧
    ∀ t ∈ I ([], a.1.2 :: a.2), submoduleFrame_4 (a.1.2 :: a.2) t a.1.2 = a.1.2 ∨
      ContDiffOnContinuousOnCondition a.1.1 1 {w | w ∈ a.2.map fun x => submoduleFrame_4 (a.1.2 :: a.2) t x - x} := by
  refine computablePredGt_2 ?_ ?_
  · refine computablePredGt_3 ?_ (by fun_prop)
    exact computablePredGt_19 existsDominatesLocalRing (by fun_prop) .snd (.const _)
  refine computablePredGt_3 ?_ (by fun_prop)
  exact computablePredGt_5 (computablePredIdentity (by fun_prop) (by fun_prop)) (computablePredGt_19 existsDominatesLocalRing (by fun_prop) (.const _) (by fun_prop))

private theorem computablePredGtPrime_6 : ComputablePred fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.2.1.Prime ∧ b.2.1 ∈ ℚ⟮b.1.2⟯ ∧
    ContDiffOnContinuousOnCondition b.1.1 (b.2.1 ^ (b.2.2.2 + 1)) {v | v ∈ [(b.2.2.1 : AlgebraicNumbers)]} ∧
      ¬ ContDiffOnContinuousOnCondition b.1.1 b.2.1 {v | v ∈ [(b.2.2.1 : AlgebraicNumbers)]} := by
  have h₁ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.1.1 := by fun_prop
  have h₂ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.1 := by fun_prop
  have h₃ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.2.1 := by fun_prop
  have h₄ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => [(b.2.2.1 : AlgebraicNumbers)] := by fun_prop
  have h₅ : Computable fun b : (ℕ × AlgebraicNumbers) × AlgebraicNumbers × ℕ × ℕ => b.2.2.2 + 1 := by fun_prop
  have h₆ := computablePredGt (ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory.computablePredGtGen ComputableAlgebraicNumbers.matrixIdentityAlgebraicNumbers) ((Computable.snd.comp (Computable.fst)).pair h₂)
  exact computablePredGt_2 (computablePredGtPrime_2 h₃) (computablePredGt_2 h₆ (computablePredGt_2 
    (computablePredGt_19 existsDominatesLocalRing h₁ (computableGtPow_6 h₂ h₅) h₄) 
    (computablePredGt_19 existsDominatesLocalRing h₁ h₂ h₄).not))

end

theorem getDIdentity_2 (field : ComputableAlgebraicNumbersCondition) :
    ComputablePred fun x : ℕ × AlgebraicNumbers => PrimeAlgebraicNumbersCondition_2 x.1 x.2 := by
  have : PrimcodableAlgebraicNumbersClass := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIffRingAut ComputableAlgebraicNumbers.matrixIdentityAlgebraicNumbers
  have yes := ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.rEPredGt_3 (computablePredEqSubmoduleFrame existsDominatesLocalRing hI)
  have no := ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.rEPredGt_3 (computablePredGtPrime_6 existsDominatesLocalRing)
  simp only [← algebraicNumbersIff_6] at no
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.of_eq fun a => ?_, no⟩
  rw [algebraicNumbersIff_5]
  dsimp only
  refine exists_congr fun l => and_congr_right' ?_
  have key (γ : RingAut AlgebraicNumbers) : submoduleFrame_4 (a.2 :: l) ((a.2 :: l).map γ) a.2 = γ a.2 ∧
      (l.map fun x => submoduleFrame_4 (a.2 :: l) ((a.2 :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨submoduleFrameIdentity γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [submoduleFrameIdentity γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, nofun, rfl⟩)
  obtain ⟨γ, -, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ

end ExplicitAbelianVarieties
