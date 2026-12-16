import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.InjectiveRingHom
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SubringMembership
import P.EffectiveAbelianVarieties.ThetaCharacteristics.CastGtNeSec
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ValuationIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InstIsAlgebraicRatAlgebraicNumbersImpl
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.XIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.MulEqPow

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r N : ℕ} {E : ℚ → k} {θ : ZmultiplesCarrier n → k}
  {U : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n}

theorem submoduleMembership_121 {a : ZmultiplesCarrier n} {m : ℕ} (d : m ∣ N) (h : m • a ∈ submoduleInProof_19 n) : N • a ∈ submoduleInProof_19 n := by
  obtain ⟨t, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem fourNeZeroSubmoduleEq (h : EvenSubmoduleCardZmultiplesData r E θ) (τ : RingAut k) (A : ComplexTori.SubmoduleCondition_5 E θ τ N U)
    (u : ∀ l ∈ submoduleInProof_19 n, ∃ l' ∈ submoduleInProof_19 n, U l = l + 32 • l') (d : 4 ∣ N) {a : ZmultiplesCarrier n} (ha : N • a ∈ submoduleInProof_19 n)
    (b : toLexInProof n 4) : τ (subIffIdeal 4 E θ a b) = subIffIdeal 4 E θ (U a) b := by
  have m := AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem four_ne_zero b
  have m₁ : N • (4 • a) ∈ submoduleInProof_19 n := by
    rw [smul_comm]
    exact nsmul_mem ha 4
  have m₂ := submoduleMembership_121 d m
  obtain ⟨l, hl, e⟩ := u _ m
  have e' : U (natDegreeEqEval b) = natDegreeEqEval b + 8 • l := nsmul_right_injective four_ne_zero (by
    simp only [← map_nsmul, e, smul_add, smul_smul, Nat.reduceMul])
  obtain ⟨s, t, hs, ht⟩ := PadicAlgClRingAutTheory.existsDotProduct m hl
  rw [subIffIdeal, subIffIdeal, map_mul, (A.2 _ m₂).2 _ m₁, (A.2 _ (by rw [smul_add]; exact add_mem m₁ m₂)).1, map_add,
    e', ← add_assoc, map_nsmul, h.mapsToIdentity _ _ (nsmul_mem hl 8), ← mul_assoc, ← h.add,
    ← mul_one (E (subIsSymm (natDegreeEqEval b) (4 • U a))), ← AddSubAssocZsmulOneTheory.mulEqOne_22 h (32 * t + s), ← h.add]
  congr 2
  generalize U a = x, natDegreeEqEval b = y at hs ⊢
  push_cast
  rw [← hs, ← ht]
  simp only [subIsSymm, ← Nat.cast_smul_eq_nsmul ℚ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm l.1 x.2, dotProduct_comm l.2 x.1]
  push_cast
  ring

theorem powIdentity_902 (h : EvenSubmoduleCardZmultiplesData r E θ) (z : N ≠ 0) {a : ZmultiplesCarrier n} (ha : N • a ∈ submoduleInProof_19 n) :
    ∃ b : toLexInProof n N, θ a ^ (2 * N) = θ (natDegreeEqEval b) ^ (2 * N) := by
  obtain ⟨b, hb⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 z ha
  obtain ⟨s, t, hs, ht⟩ := PadicAlgClRingAutTheory.existsDotProduct (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem z b) hb
  refine ⟨b, ?_⟩
  have := AddSubAssocZsmulOneTheory.iccEqW_2 h (Finset.range (2 * N)) fun _ => (a - natDegreeEqEval b).1 ⬝ᵥ (a - natDegreeEqEval b).2 + subIsSymm (natDegreeEqEval b) (a - natDegreeEqEval b)
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  conv_lhs => rw [← add_sub_cancel (natDegreeEqEval b) a, h.mapsToIdentity _ _ hb]
  rw [mul_pow, this]
  refine (congrArg (· * _) ((congrArg E ?_).trans (AddSubAssocZsmulOneTheory.mulEqOne_22 h (N * t + s)))).trans (one_mul _)
  push_cast
  rw [← hs, ← ht, AddSubAssocZsmulOneTheory.smulSndEq (N • natDegreeEqEval b), map_nsmul, LinearMap.smul_apply, ← AddSubAssocZsmulOneTheory.smulSndEq, nsmul_eq_mul]
  ring

end

section
variable {g : ℕ} {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {L : snocLast} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers}

theorem inlIdentityEqMul_2 (h : AlgebraicNumbersMatrixIntermediate e Ω c E θ) (a : ZmultiplesCarrier (Fin g)) (b : toLexInProof (Fin g) 4) :
    ThetaCharacteristics.K.inlIdentity 4 Ω (existsEncArr a) b = c * e (subIffIdeal 4 E θ a b) := by
  rw [← ComplexTori.T.RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, subIffIdeal, subIffIdeal, map_mul, h.ex, h.polynomialMvPolynomial, mul_left_comm]

theorem submoduleIdentity_198 (h : AlgebraicNumbersMatrixIntermediate e Ω c E θ) {a a' : ZmultiplesCarrier (Fin g)} {x : AlgebraicNumbers}
    (p : subIffIdeal 4 E θ a = x • subIffIdeal 4 E θ a') : (a : ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)) = a' := by
  obtain ⟨l, hl⟩ := ComplexTori.T.RingAutSumUpdateOfMemTheory.inj h.sg (a := existsEncArr a) (a' := existsEncArr a') (c := e x) (funext fun b => by
    rw [Pi.smul_apply, inlIdentityEqMul_2 h, inlIdentityEqMul_2 h, p, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_left_comm])
  refine QuotientAddGroup.eq_iff_sub_mem.2 (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, ?_⟩)
  rw [← sub_eq_iff_eq_add'.2 hl]
  ext <;> simp [existsEncArr]

theorem existsZModExpPeriod (h : AlgebraicNumbersMatrixIntermediate e Ω c E θ) (k : ∀ (τ : DualCondition L) (N : ℕ), N ≠ 0 → ∃ U, ComplexTori.SubmoduleCondition_5 E θ τ.1 N U ∧
    ∀ l ∈ submoduleInProof_19 (Fin g), ∃ l' ∈ submoduleInProof_19 (Fin g), U l = l + 32 • l') :
    ∃ Φ : ClosedAppSubAppData L (Fin g), J.IsOpenIsConnectedCondition E θ Φ ∧ LstSubgroupCondition E θ Φ := by
  have zMod_10 := expPeriod h
  let P : DualCondition L → ZmultiplesCarrier (Fin g) → ZmultiplesCarrier (Fin g) → Prop := fun τ a a' =>
    ∃ c : AlgebraicNumbers, c ≠ 0 ∧ (fun b => τ.1 (subIffIdeal 4 E θ a b)) = c • subIffIdeal 4 E θ a'
  have one : ∀ τ a a' a'', P τ a a' → (P τ a a'' ↔ (a' : ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)) = a'') := by
    rintro τ a a' a'' ⟨x, x0, p⟩
    refine ⟨fun ⟨y, _, q⟩ => submoduleIdentity_198 h (x := x⁻¹ * y) (by
      rw [mul_smul, ← q, p, inv_smul_smul₀ x0]), fun q => ?_⟩
    obtain ⟨y, y0Impl, q'⟩ := PrImpl.mapsToIdentity zMod_10 zMod_10 (a := a') (a' := a') (b := a') (b' := a'')
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩ (by simp) (QuotientAddGroup.eq_iff_sub_mem.1 q.symm)
    exact ⟨x * y, mul_ne_zero x0 y0Impl, by rw [p, q', mul_smul]⟩
  have subMembership : ∀ (τ : DualCondition L) (N : ℕ), N ≠ 0 → ∃ U, ComplexTori.SubmoduleCondition_5 E θ τ.1 N U ∧
      ∀ a, N • a ∈ submoduleInProof_19 _ → P τ a (U a) := fun τ N z => by
    obtain ⟨U, A, u⟩ := k τ (4 * N) (by omega)
    have up : ∀ {a : ZmultiplesCarrier (Fin g)}, N • a ∈ submoduleInProof_19 _ → (4 * N) • a ∈ submoduleInProof_19 _ := submoduleMembership_121 (dvd_mul_left N 4)
    exact ⟨U, ⟨A.1, fun a ha => ⟨(A.2 a (up ha)).1, fun b hb => (A.2 a (up ha)).2 b (up hb)⟩⟩,
      fun a ha => ⟨1, one_ne_zero, funext fun b => by
        rw [one_smul]
        exact fourNeZeroSubmoduleEq zMod_10.matrixInProof_21 τ.1 A u (dvd_mul_right 4 N) (up ha) b⟩⟩
  choose f hf using fun (τ : DualCondition L) (a : ZmultiplesCarrier (Fin g)) => show ∃ a', P τ a a' by
    obtain ⟨m, m0, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨U, -, u⟩ := subMembership τ m m0
    exact ⟨_, u a hm⟩
  have ex : ∀ τ : DualCondition L, ∃ ψ : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)), ∀ a : ZmultiplesCarrier (Fin g),
      ψ a = f τ a := fun τ => by
    refine ⟨QuotientAddGroup.lift (submoduleInProof_19 _) (AddMonoidHom.mk' (fun a => (f τ a : ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)))
      fun a b => ?_) fun l hl => ?_, fun a => rfl⟩
    · obtain ⟨m, m0, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
      obtain ⟨m', m1, hm'⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap b
      obtain ⟨U, -, u⟩ := subMembership τ (m * m') (mul_ne_zero m0 m1)
      have ha := submoduleMembership_121 (dvd_mul_right m m') hm
      have hb := submoduleMembership_121 (dvd_mul_left m' m) hm'
      rw [(one _ _ _ _ (hf τ a)).1 (u a ha), (one _ _ _ _ (hf τ b)).1 (u b hb),
        (one _ _ _ _ (hf τ _)).1 (u (a + b) (by rw [smul_add]; exact add_mem ha hb)), map_add]
      rfl
    · obtain ⟨U, A, u⟩ := subMembership τ 1 one_ne_zero
      exact ((one _ _ _ _ (hf τ l)).1 (u l (by rwa [one_smul]))).trans
        ((QuotientAddGroup.eq_zero_iff _).2 (A.1 l hl))
  choose ψ hψ using ex
  have key : ∀ τ (a b : ZmultiplesCarrier (Fin g)), ψ τ a = b ↔ P τ a b := fun τ a b => by
    rw [hψ, one _ _ _ _ (hf τ a)]
  let Φ : ClosedAppSubAppData L (Fin g) :=
    { toFun := ψ
      map_one' := AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (key 1 a a).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      map_mul' := fun g g' => AddMonoidHom.ext fun x => by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ g' a)
        obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (ψ g b)
        obtain ⟨μ, valueNeZero_2, p⟩ := (key g' a b).1 hb.symm
        obtain ⟨ν, hValuePos_28, q⟩ := (key g b d).1 hd.symm
        refine ((key (g * g') a d).2 ⟨g.1 μ * ν, mul_ne_zero ((map_ne_zero g.1).2 valueNeZero_2) hValuePos_28,
          funext fun i => ?_⟩).trans (hd.trans (congrArg (ψ g) hb))
        change g.1 (g'.1 _) = _
        have p' := congrFun p i
        have q' := congrFun q i
        simp only [Pi.smul_apply, smul_eq_mul] at p' q' ⊢
        rw [p', map_mul, q', mul_assoc] }
  refine ⟨Φ, ⟨fun τ N z => (subMembership τ N z).imp fun U u => ⟨u.1, fun a ha => (key τ _ _).2 (u.2 a ha)⟩,
    fun N z => ?_⟩, fun τ a a' p => (key τ a a').1 p⟩
  classical
  refine ⟨Finset.univ.image fun p : toLexInProof (Fin g) N × toLexInProof (Fin g) 4 => subIffIdeal 4 E θ (natDegreeEqEval p.1) p.2,
    fun τ t y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 z (c := a) ((QuotientAddGroup.eq_zero_iff _).1 hy)
  rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
  exact (key τ _ _).2 ⟨1, one_ne_zero, funext fun i => by
    rw [one_smul]
    exact t _ (Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩)⟩

end

theorem algebraicNumbersIdentity_13 : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (e : AlgebraicNumbers →+* ℂ) (E : ℚ → AlgebraicNumbers) (L : snocLast) [NumberField L] (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ)
    (y : toLexInProof (Fin g) (R g) → AlgebraicNumbers), (∀ t, e (E t) = ex t) → E (1 / R g ^ 2) ∈ L → (∀ b, y b ∈ L) →
    subringMvPolynomial Ω → (∀ b, intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) = c * e (y b)) → ∃ (θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers) (Φ : ClosedAppSubAppData L (Fin g)),
      AlgebraicNumbersAddMonoidEndData E θ Φ ∧ AlgebraicNumbersMatrixIntermediate e Ω c E θ ∧ LstSubgroupCondition E θ Φ ∧ ∀ b, θ (natDegreeEqEval b) = y b := by
  obtain ⟨R, matrixInProof_11, hR⟩ := castGtNeSec
  refine ⟨R, matrixInProof_11, fun g => ⟨(hR g).1, (hR g).2.1, fun e E L _ Ω c y hE l₁ l₂ s hy => ?_⟩⟩
  obtain ⟨z, d, k⟩ := hR g
  have c0 : c ≠ 0 := fun c0 => s.valueNeZero_10 (m := R g) (even_iff_two_dvd.2 ((by decide : 2 ∣ 8).trans d)) z
    (existsEncArr 0) (funext fun b => by
      rw [← ComplexTori.T.RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, subIffIdeal, smul_zero, zero_add, hy, c0, zero_mul, mul_zero, Pi.zero_apply])
  have hy' : ∀ b, intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) / c = e (y b) := fun b => by rw [hy, mul_div_cancel_left₀ _ c0]
  have h₁ : e (E (1 / R g ^ 2)) = ex (1 / R g ^ 2) := by rw [hE]; simp
  have tt := intermediateFieldGt_2 s one_ne_zero
  choose θ hθ using fun a : ZmultiplesCarrier (Fin g) => show ∃ w, e w = intermediateFieldInProof Ω (existsEncArr a) / c by
    obtain ⟨m, m0, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨w, hw⟩ : (intermediateFieldInProof Ω (existsEncArr a) / c) ^ (2 * m) ∈ e.range := by
      refine xMemRange_2 ((Set.finite_range
        fun b : toLexInProof (Fin g) m => (intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) / c) ^ (2 * m)).subset ?_)
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨U, A, -⟩ := k Ω c σ s c0 (by rw [← h₁, hσ]) (fun b => by rw [hy', hσ]) m m0
      obtain ⟨b, hb⟩ := powIdentity_902 tt m0 (a := U a) (by rw [← map_nsmul]; exact A.1 _ hm)
      refine ⟨b, ?_⟩
      rw [map_pow, (A.2 a hm).1]
      simp only [div_pow, hb]
    refine xIdentity_89 e (IsAlgebraic.of_pow (n := 2 * m) (by omega) ?_)
    rw [← hw]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic w).algHom e.toRatAlgHom
  have minpolyIdentity : AlgebraicNumbersMatrixIntermediate e Ω c E θ := ⟨s, hE, fun a => by rw [hθ, mul_div_cancel₀ _ c0]⟩
  have eyImpl : ∀ b, θ (natDegreeEqEval b) = y b := fun b => e.injective (by rw [hθ, hy'])
  have : Countable AlgebraicNumbers := Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgebraicNumbers).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨Φ, lc, co⟩ := existsZModExpPeriod (L := L) minpolyIdentity fun τ N inlInr_2 => by
    obtain ⟨σ, hσ⟩ := ThetaCharacteristics.K.algebraicNumbersIdentity_3 e (e.comp τ.1.toRingHom)
    replace hσ : ∀ x, σ (e x) = e (τ.1 x) := hσ
    obtain ⟨U, A, u⟩ := k Ω c σ s c0 (by rw [← h₁, hσ, τ.2 _ l₁])
      (fun b => by rw [hy', hσ, τ.2 _ (l₂ b)]) N inlInr_2
    exact ⟨U, ⟨A.1, fun a ha => ⟨e.injective (by rw [← hσ, hθ, hθ]; exact (A.2 a ha).1),
      fun b hb => e.injective (by rw [← hσ, hE, hE]; exact (A.2 a ha).2 b hb)⟩⟩, u⟩
  choose m hm using fun b => show ∃ m, ∀ (p : ℕ) [Fact p.Prime] (ε : AlgebraicNumbers →+* PadicAlgCl p), m < p →
      y b ≠ 0 → ‖ε (y b)‖ = 1 by
    by_cases y0Impl : y b = 0
    · exact ⟨0, fun _ _ _ _ n => absurd y0Impl n⟩
    obtain ⟨m, hm⟩ := InstIsAlgClosureRestrictNormalHomTheory.existsPrime_2 (M := L) (z := ⟨y b, l₂ b⟩) fun q => y0Impl (congrArg Subtype.val q)
    exact ⟨m, fun p _ ε l _ => hm p l (ε.comp (algebraMap L AlgebraicNumbers))⟩
  refine ⟨θ, Φ, J.injectiveRingHom_2 minpolyIdentity c0 lc ⟨2 + ∑ b, m b, ?_⟩, minpolyIdentity, co, eyImpl⟩
  rintro τ ⟨p, _, ε, l, f⟩ j x hx
  have u : ∀ b, y b ≠ 0 → ‖ε (y b)‖ = 1 := fun b => hm b p ε (by
    have := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ b)
    omega)
  refine valuationIdentity_20 (expPeriod minpolyIdentity) co (by omega) d z (fun b => ?_) f j x hx
  obtain ⟨b', q, n⟩ := (MatrixIntermediateFieldCondition_6.aevalNeEval h₁ d z ⟨c, Ω, c0, s, hy⟩ 0).1 b
  refine ⟨b', q, ?_⟩
  simp only [eyImpl]
  refine ⟨n, fun b'' => ?_⟩
  rw [u _ n]
  by_cases y0Impl : y b'' = 0
  · simp [y0Impl]
  · exact (u _ y0Impl).le

end ThetaConstants.K

end
