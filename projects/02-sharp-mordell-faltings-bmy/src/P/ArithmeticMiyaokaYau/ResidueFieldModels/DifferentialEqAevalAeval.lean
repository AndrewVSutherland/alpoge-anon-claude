import P.ArithmeticMiyaokaYau.ResidueFieldModels.CoeMemNonunitsIffNonunits

noncomputable section

namespace Arithmetic.Parshin.DerivationIntermediateFieldCondition

open Module FunctionFieldCurves DynamicalSetting Scheme IsLocalRing
open scoped Classical TensorProduct

namespace ZModTailDistSigData

theorem isLocalHomInProof_3 {F E : Type} [Field F] [Field E] (f : F →+* E) {O : ValuationSubring F} {Q : ValuationSubring E}
    (ι : O →+* Q) (hQ : ∀ a, f a ∈ Q → a ∈ O) (hι : ∀ a, (ι a : E) = f a) : IsLocalHom ι := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_left_inv
  have h1 : (u : E) * f a = 1 := hι a ▸ congrArg Subtype.val hu
  have h2 : (a : F)⁻¹ ∈ O := hQ _ (by rw [map_inv₀, ← eq_inv_of_mul_eq_one_left h1]; exact u.2)
  exact .of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ ((_root_.map_ne_zero _).1 (right_ne_zero_of_mul_eq_one h1))))⟩

theorem uNeFinrank {Q : ValuationSubring AlgebraicClosureCarrier} {z : AlgebraicClosureCarrier} (hz : z ∉ Q) (a b : Q) :
    (∃ q : ℕ, (q : ResidueField Q) = 0 ∧ residue Q a ^ q = residue Q a) ∧ (¬IsUnit a → b ≠ 0 → ∃ n, b ∣ a ^ n) := by
  let E := IntermediateField.adjoin ℚ ({z, a.1, b.1} : Set AlgebraicClosureCarrier)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField E := {}
  have m : ∀ x ∈ ({z, a.1, b.1} : Set AlgebraicClosureCarrier), x ∈ E := fun x hx => IntermediateField.subset_adjoin _ _ hx
  obtain ⟨_, _⟩ := closedCondition E (Q.comap (algebraMap E AlgebraicClosureCarrier)) fun h => hz (h.ge (ValuationSubring.mem_top ⟨z, m z (by simp)⟩))
  obtain ⟨j, _, ⟨a', ha⟩, b', hb⟩ : ∃ j : Q.comap (algebraMap E AlgebraicClosureCarrier) →+* Q, IsLocalHom j ∧ a ∈ j.range ∧ b ∈ j.range :=
    ⟨((algebraMap E AlgebraicClosureCarrier).comp (ValuationSubring.subtype _)).codRestrict Q fun x => x.2,
      isLocalHomInProof_3 (algebraMap E AlgebraicClosureCarrier) _ (fun _ => id) fun _ => rfl, ⟨⟨⟨_, m a (by simp)⟩, a.2⟩, rfl⟩, ⟨⟨_, m b (by simp)⟩, b.2⟩, rfl⟩
  rw [← ha, ← hb]
  refine ⟨?_, fun h1 h2 => ?_⟩
  · have := Fintype.ofFinite (ResidueField (Q.comap (algebraMap E AlgebraicClosureCarrier)))
    exact ⟨_, by simpa only [map_natCast, map_zero] using congrArg (ResidueField.map j) (FiniteField.cast_card_eq_zero _),
      by simpa using congrArg (ResidueField.map j) (FiniteField.pow_card (residue _ a'))⟩
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Q.comap (algebraMap E AlgebraicClosureCarrier))
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := b') (fun h => h2 (by simp [h])) hπ
    have h3 : π ∣ a' := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ fun h : IsUnit a' => h1 (h.map j))
    exact ⟨n, map_pow j a' n ▸ map_dvd j (hn.dvd.trans (pow_dvd_pow_of_dvd h3 n))⟩

variable {B : Type} [CommRing B]

theorem totalDegreeEqAeval_2 (I p : Ideal B) [p.IsPrime] (x : B) (h : ∀ (n : ℕ), ∀ s ∉ p, x ^ n * s ∉ I) :
    ∃ q : Ideal B, q.IsPrime ∧ I ≤ q ∧ q ≤ p ∧ x ∉ q := by
  obtain ⟨q, h1, h2, h3⟩ := I.exists_le_prime_disjoint (.powers x ⊔ p.primeCompl) (Set.disjoint_right.2 fun y hy => by
    obtain ⟨_, ⟨n, rfl⟩, s, hs, rfl⟩ := Submonoid.mem_sup.1 hy
    exact h n s hs)
  exact ⟨q, h1, h2, fun s hs => by_contra fun h => Set.disjoint_left.1 h3 hs (Submonoid.mem_sup_right h),
    fun h => Set.disjoint_left.1 h3 h (Submonoid.mem_sup_left (Submonoid.mem_powers x))⟩

theorem idealNeZero [IsDomain B] [IsNoetherianRing B] {k : Type} [Field k] (δ : Derivation ℤ B B) (e : B →+* k) {π : B}
    (h0 : δ ≠ 0) (hAlgebraMapNeZero_2 : π ≠ 0) (h1 : δ π = 0) (h2 : e π = 0) (h3 : (Ideal.span {π}).IsRadical)
    (h4 : ∀ a : k, ∃ q : ℕ, (q : k) = 0 ∧ a ^ q = a) :
    (∃ q : Ideal B, q.IsPrime ∧ q ≤ RingHom.ker e ∧ π ∈ q ∧ ∃ x ∉ q, e x = 0) ∧
      ∃ q : Ideal B, q.IsPrime ∧ q ≤ RingHom.ker e ∧ π ∉ q ∧ ∃ b ∈ q, b ≠ 0 := by
  have := RingHom.ker_isPrime e
  obtain ⟨x, hx, hx'⟩ : ∃ x, e x = 0 ∧ ∀ s w, e s ≠ 0 → s * x ≠ π * w := by
    by_contra! h
    let R := Localization.AtPrime (RingHom.ker e)
    have : IsNoetherianRing R := IsLocalization.isNoetherianRing (RingHom.ker e).primeCompl _ ‹_›
    have m : ∀ b c, e b = 0 → algebraMap B R (b * δ c) ∈ maximalIdeal R • Ideal.span (.range fun b => algebraMap B R (δ b)) :=
      fun b c hb => map_mul (algebraMap B R) b _ ▸ Submodule.smul_mem_smul
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff R (RingHom.ker e) b).2 hb) (Ideal.subset_span ⟨c, rfl⟩)
    have h5 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ (IsNoetherian.noetherian _)
      (Ideal.span_le (s := .range fun b => algebraMap B R (δ b)).2 ?_) (maximalIdeal_le_jacobson _)
    · exact h0 (Derivation.ext fun b => IsLocalization.injective R (RingHom.ker e).primeCompl_le_nonZeroDivisors
        ((Ideal.span_eq_bot.1 h5 _ ⟨b, rfl⟩).trans (map_zero _).symm))
    rintro _ ⟨b, rfl⟩
    obtain ⟨q, q1Impl, q2Impl⟩ := h4 (e b)
    have q3Impl : e (b ^ q - b) = 0 := by rw [map_sub, map_pow, q2Impl, sub_self]
    obtain ⟨s, w, s1, s2⟩ := h _ q3Impl
    have s3Impl : s * δ b = (s * q * b ^ (q - 1)) * δ b + (b ^ q - b) * δ s - π * δ w := by
      have := congrArg δ s2
      simp only [Derivation.leibniz, map_sub, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul] at this
      linear_combination -this
    refine (Ideal.unit_mul_mem_iff_mem _ ((IsLocalization.AtPrime.isUnit_to_map_iff R (RingHom.ker e) s).2 s1)).1 ?_
    rw [← map_mul, s3Impl, map_sub, map_add]
    exact sub_mem (add_mem (m _ _ (by simp [q1Impl])) (m _ _ q3Impl)) (m _ _ h2)
  obtain ⟨p, p1, p2, p3Impl, primrecGtPair⟩ := totalDegreeEqAeval_2 (.span {π}) (RingHom.ker e) x fun n s hs h => by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (h3 ⟨n + 1, show (s * x) ^ (n + 1) ∈ _ by
      rw [show (s * x) ^ (n + 1) = s ^ n * x * (x ^ n * s) by ring]; exact Ideal.mul_mem_left _ _ h⟩)
    exact hx' s w hs hw
  refine ⟨⟨p, p1, p3Impl, p2 (Ideal.subset_span rfl), x, primrecGtPair, hx⟩, ?_⟩
  obtain ⟨b, b1Impl, b2Impl⟩ := Set.not_subset.1 (mt (Ideal.subset_union_prime_finite (f := id) (I := RingHom.ker e)
    (Ideal.finite_minimalPrimes_of_isNoetherianRing B (.span {π})) ⊤ ⊤ fun i h _ _ => h.1.1).1
      fun ⟨i, h, h'⟩ => primrecGtPair (h.2 ⟨p1, p2⟩ (p3Impl.trans h') (h' hx)))
  have b3Impl : ∀ u, b * u ∈ Ideal.span {π} → u ∈ Ideal.span {π} := fun u hu => h3 (Ideal.sInf_minimalPrimes.le
    (Ideal.mem_sInf.2 fun {i} h => (h.1.1.mem_or_mem (h.1.2 hu)).resolve_left fun h' => b2Impl (Set.mem_biUnion h h')))
  obtain ⟨q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := totalDegreeEqAeval_2 (.span {b}) (RingHom.ker e) π fun n s hs h => by
    induction n with
    | zero => exact hs ((Ideal.span_singleton_le_iff_mem _).2 b1Impl (by simpa using h))
    | succ n ih =>
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 h
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 (b3Impl u (Ideal.mem_span_singleton.2 ⟨π ^ n * s, by rw [← hu]; ring⟩))
      exact ih (Ideal.mem_span_singleton.2 ⟨w, mul_left_cancel₀ hAlgebraMapNeZero_2 (by linear_combination hu)⟩)
  exact ⟨q, q1Impl, q3Impl, q4Impl, b, q2Impl (Ideal.subset_span rfl), fun h => primrecGtPair (p2 (b3Impl x (by simp [h])))⟩

end ZModTailDistSigData

theorem differentialEqAevalAeval : MvPolynomialReflMoveIntegerCases := by
  intro F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι
  have := (closedCondition F O hO).1
  have := ZModTailDistSigData.isLocalHomInProof_3 (algebraMap F AlgebraicClosureCarrier) ι (fun a => (hQ a).1) hι
  obtain ⟨z, hz⟩ : ∃ z, z ∉ O := not_forall.1 fun h => hO (eq_top_iff.2 fun z _ => h z)
  have rk := ZModTailDistSigData.uNeFinrank (mt (hQ z).1 hz)
  refine ⟨fun p hp => or_iff_not_imp_left.2 fun h => (le_maximalIdeal hp.ne_top).antisymm fun a ha => ?_,
    fun B θ S e he π hπ => ?_⟩
  · obtain ⟨b, b1Impl, b2Impl⟩ := p.ne_bot_iff.1 h
    obtain ⟨n, hn⟩ := (rk a b).2 ha b2Impl
    exact hp.mem_of_pow_mem n (p.mem_of_dvd hn b1Impl)
  have := S.fin
  have := S.mvPolynomialEqEval
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  let δ : Derivation ℤ B B := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun b => ⟨_, S.intermediateFieldAlgebraicNumbers _ b.2⟩)
    fun a b => Subtype.ext (by simp [add_div]))) fun a b => Subtype.ext (by simp [add_div, mul_div_assoc])
  obtain ⟨⟨p, p1, p2, p3Impl, x, primrecGtPair, primrecGt⟩, q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := ZModTailDistSigData.idealNeZero δ e (π := algebraMap O B π) (fun h => by
      have h1 : ∀ b : B, d (algebraMap B K₀ b) = 0 := fun b =>
        (div_eq_zero_iff.1 (congrArg Subtype.val (DFunLike.congr_fun h b))).resolve_right S.ne
      obtain ⟨t, ht⟩ := hx
      have h2 := hd t
      obtain ⟨u, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := B) t
      have finsuppStrictBound : algebraMap B K₀ w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
      rw [ht, X.hD, isDiscreteValuationRingHrest.valueEqZero_165 d finsuppStrictBound (div_mul_cancel₀ _ finsuppStrictBound) (h1 u) (h1 w), map_zero] at h2
      exact one_ne_zero h2)
    (fun h => hπ.ne_zero (Subtype.ext ((_root_.map_eq_zero (algebraMap F K₀)).1 (congrArg Subtype.val h))))
    (Subtype.ext (div_eq_zero_iff.2 (.inl (d.map_algebraMap π))))
    ((he π).trans ((residue_eq_zero_iff _).2 fun h => hπ.not_isUnit (isUnit_of_map_unit ι π h)))
    (by simpa [hπ.maximalIdeal_eq, Ideal.map_span] using closedCondition_8.isLocalRingMaximalIdeal O B S.red)
    fun a => by obtain ⟨a, rfl⟩ := residue_surjective a; exact (rk a 0).1
  exact ⟨⟨p, p1, p2.lt_of_ne fun h => primrecGtPair (h.ge primrecGt), p3Impl⟩, q, q1Impl, q2Impl, q.ne_bot_iff.2 q4Impl, q3Impl⟩

end Arithmetic.Parshin.DerivationIntermediateFieldCondition
