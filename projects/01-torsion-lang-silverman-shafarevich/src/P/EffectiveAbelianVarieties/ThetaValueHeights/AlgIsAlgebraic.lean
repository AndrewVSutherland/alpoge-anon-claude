import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.MinpolyIdentityPrimeDvdPrimeIffEqGt
import P.EffectiveAbelianVarieties.CoordinateChartHeights.QuotientAddGroupMk
import P.EffectiveAbelianVarieties.ThetaValueHeights.TermPosDef

namespace ExplicitAbelianVarieties.ThetaHeights

namespace PrimeMatrixCondition_11

open ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting ThetaConstants ThetaConstants.K ThetaConstants.K.subgroupInProof_4 Matrix Polynomial

theorem algebraMapEqY_2 (e : AlgebraicNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ z, e z = x := by
  have q₀ : minpoly ℚ x ≠ 0 := minpoly.ne_zero h.isIntegral
  set P := (minpoly ℚ x).map (algebraMap ℚ AlgebraicNumbers)
  have sp : P.Splits := IsAlgClosed.splits P
  have he : e.comp (algebraMap ℚ AlgebraicNumbers) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
  have ne : P.map e ≠ 0 := by
    rw [Polynomial.map_map, he]
    exact Polynomial.map_ne_zero q₀
  have hx : x ∈ (P.map e).roots := by
    rw [mem_roots ne, Polynomial.map_map, he, IsRoot, eval_map, ← aeval_def, minpoly.aeval]
  rw [sp.roots_map_of_ne_zero ne, Multiset.mem_map] at hx
  obtain ⟨z, -, hz⟩ := hx
  exact ⟨z, hz⟩

theorem evalNeZero_3 {g : ℕ} (a : ZmultiplesCarrier (Fin g)) : ∃ (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)), M ≠ 0 ∧ 2 ∣ M ∧
    existsEncArr a = ExplicitAbelianVarieties.nNeValuation M l := by
  obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
  obtain ⟨z, hz⟩ := AddSubAssocZsmulOneTheory.isIntegralIff_2.1 hm
  refine ⟨2 * m, 2 • z, by positivity, dvd_mul_right 2 m, ?_⟩
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  have h1 (i) : (m : ℚ) * a.1 i = z.1 i := by simpa [AddSubAssocZsmulOneTheory.isIntegralInProof] using congrFun (congrArg Prod.fst hz) i
  have h2 (i) : (m : ℚ) * a.2 i = z.2 i := by simpa [AddSubAssocZsmulOneTheory.isIntegralInProof] using congrFun (congrArg Prod.snd hz) i
  ext i
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h1 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [existsEncArr, ExplicitAbelianVarieties.nNeValuation, weierstrassPIdentity, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp
  · have := congrArg (fun q : ℚ => (q : ℝ)) (h2 i)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    simp only [existsEncArr, ExplicitAbelianVarieties.nNeValuation, weierstrassPIdentity, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    push_cast [nsmul_eq_mul]
    rw [← this]
    field_simp

theorem existsAlgebraicNumbers_5 {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (e : AlgebraicNumbers →+* ℂ) {κ : ℂ} (infinitePlaceInProof : κ ≠ 0)
    (alg : ∀ b, IsAlgebraic ℚ (intermediateFieldInProof_3 8 Ω b / κ)) : ∃ (E : ℚ → AlgebraicNumbers) (θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers), AlgebraicNumbersMatrixIntermediate e Ω κ E θ := by
  choose E hE using fun t : ℚ => algebraMapEqY_2 e (SpanBoundArithmeticActionCondition.isAlgebraicInProof_12 t)
  have (a : ZmultiplesCarrier (Fin g)) : ∃ z, e z = intermediateFieldInProof Ω (existsEncArr a) / κ := by
    refine algebraMapEqY_2 e ?_
    obtain ⟨M, l, M₀, two, hl⟩ := evalNeZero_3 a
    have := isAlgebraicValuationIdentity (N := 1) h infinitePlaceInProof alg M₀ two (one_dvd M) l 0
    have e0 : mvPolynomialEqAeval (0 : toLexInProof (Fin g) 1) = 0 := by ext <;> simp [mvPolynomialEqAeval]
    rw [belowEqIsLeft h.1, algebraicIndependentEqZero, e0, add_zero, ← hl] at this
    simpa [sym, ThetaCharacteristics.K.ex] using this
  choose θ hθ using this
  exact ⟨E, θ, ⟨h, hE, fun a => by rw [hθ, mul_div_cancel₀ _ infinitePlaceInProof]⟩⟩

section Reduction

variable {g : ℕ} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ} {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers}
  {p : ℕ} [Fact p.Prime] {ε : AlgebraicNumbers →+* PadicAlgCl p}

theorem mulIdentity_1192 (minpolyIdentity : AlgebraicNumbersMatrixIntermediate e Ω c E θ) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hRDivisibility : 8 ∣ r)
    (u : TwoFamGenSymData ε fun b : toLexInProof (Fin g) r => θ (natDegreeEqEval b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : ZmultiplesCarrier (Fin g) → F), ratFuncSubmodule E' θ' ∧ ElimCondition 2 θ' ∧
      IsPrimitiveRootCondition E' ∧ ∀ (γ : RingAut AlgebraicNumbers) (w : AlgebraicNumbers) (a a' : ZmultiplesCarrier (Fin g)), SubalgebraMatrixCondition ε 1 γ →
        (∀ b, γ (subIffIdeal 4 E θ a b) = w * subIffIdeal 4 E θ a' b) → ∃ c, ∀ b, subIffIdeal 4 E' θ' a b = c * subIffIdeal 4 E' θ' a' b := by
  have h := expPeriod minpolyIdentity
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := PadicAlgClRingAutTheory.surjectiveIffValuation ε
  obtain ⟨m, ϑ, m0, hθ, mulIdentity_5⟩ := mulDistinct_7 hR hρ t h hRDivisibility r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (normEqOne_2 h s).le⟩
  have k := subtypeSubtypeInjectiveGt ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := valueNeZero_121 (F := F) t
  have s := k.aevalIdentity_2 t' hRDivisibility r₀ mulIdentity_5
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : ratFuncSubmodule (fun s => ε (E s)) fun a => ε (ϑ a) := subtypeSubtypeInjectiveGt (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : toLexInProof (Fin g) 4, ε (ϑ (a + natDegreeEqEval b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) four_ne_zero (existsEncArr ((4 : ℚ)⁻¹ • a)))
    rw [lab_2.inlIdentityEqMul minpolyIdentity, subIffIdeal, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := elimCondition_8 k t' s fun a => by
    obtain ⟨b, o⟩ := normEqOne_11 k' two (normEqOne_2 h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun n hn => ?_, fun γ y a a' f hy => ?_⟩
  · have n0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have : NeZero (n : F) := ⟨hn⟩
    have p1 : IsPrimitiveRoot (w (2 / n)) n := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp n n0 using 1
      change e (E _) = _
      rw [minpolyIdentity.ex, ThetaCharacteristics.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero n0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : ZmultiplesCarrier (Fin g) → toLexInProof (Fin g) 4 → R,
      (∀ a b, subIffIdeal 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, subIffIdeal 4 E θ a b = m * x a b :=
    ⟨fun a b => w (subIsSymm (natDegreeEqEval b) (4 • a)) * ϑ (4 • a + natDegreeEqEval b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [subIffIdeal, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  let τ : DualCondition (⊥ : snocLast) := ⟨γ, fun z hz => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hz
    exact RingHom.congr_fun (RingHom.ext_rat ((γ : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap ℚ AlgebraicNumbers)) (algebraMap ℚ AlgebraicNumbers)) q⟩
  simp only [v]
  refine (cNePow_2 hR hρ one_ne_zero (τ := τ) f (κ := y * m / γ m) (fun b => ?_)
    (by simpa only [v] using valueNeZero_111 k s' a) (by simpa only [v] using valueNeZero_111 k s' a')).imp
    fun _ o b => (pow_one _).symm.trans (o.2 b)
  have := hy b
  rw [v', v', map_mul] at this
  change γ _ = _
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero γ).2 m0), mul_comm, this, mul_assoc]

end Reduction

end PrimeMatrixCondition_11

open ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting ThetaConstants ThetaConstants.K PrimeMatrixCondition_11 in
theorem algIsAlgebraic : PrimeMatrixCondition_11 := by
  intro g p _ Ω e ι y σ γ a a' n κ h t hy hl hσ f hn hna hκ
  obtain ⟨c, c₀, hc⟩ := hy
  have hcb (b : toLexInProof (Fin g) 8) : intermediateFieldInProof_3 8 Ω b = c * e (y b) := congrFun hc b
  have alg (b) : IsAlgebraic ℚ (intermediateFieldInProof_3 8 Ω b / c) := by
    rw [hcb, mul_div_cancel_left₀ _ c₀]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y b)).algHom e.toRatAlgHom
  obtain ⟨E, θ, minpolyIdentity⟩ := PrimeMatrixCondition_11.existsAlgebraicNumbers_5 h e c₀ alg
  have zMod_10 := expPeriod minpolyIdentity
  have actionEq_3 (b : toLexInProof (Fin g) 8) : existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b := by
    ext i <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]
  have hToLexIdentity (b : toLexInProof (Fin g) 8) : θ (natDegreeEqEval b) = y b := by
    refine e.injective (mul_left_cancel₀ c₀ ?_)
    rw [← minpolyIdentity.polynomialMvPolynomial, actionEq_3, ← hcb, intermediateFieldInProof_3]
  have valuationLtOne : TwoFamGenSymData ι fun b : toLexInProof (Fin g) 8 => θ (natDegreeEqEval b) := fun b => by
    obtain ⟨b₄, o⟩ := Function.ne_iff.1
      (minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) four_ne_zero (existsEncArr ((4 : ℚ)⁻¹ • natDegreeEqEval b)))
    rw [lab_2.inlIdentityEqMul minpolyIdentity, subIffIdeal, show 4 • (4 : ℚ)⁻¹ • natDegreeEqEval b = natDegreeEqEval b by module] at o
    have o' : θ (natDegreeEqEval b + natDegreeEqEval b₄) ≠ 0 := fun z => o (by rw [z, mul_zero, map_zero, mul_zero]; rfl)
    obtain ⟨d, hd⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 (by norm_num : (8 : ℕ) ≠ 0) (c := natDegreeEqEval b + natDegreeEqEval b₄) (by
      rw [smul_add]
      refine add_mem (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem (by norm_num) b) ?_
      rw [show (8 : ℕ) = 2 * 4 from rfl, mul_smul]
      exact nsmul_mem (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem four_ne_zero b₄) 2)
    have hper := zMod_10.matrixInProof_21.mapsToIdentity (natDegreeEqEval d) _ hd
    rw [add_sub_cancel] at hper
    have d₀ : θ (natDegreeEqEval d) ≠ 0 := fun z => o' (by rw [hper, z, mul_zero])
    refine ⟨d, ?_, d₀, fun b' => ?_⟩
    · have : 4 • (natDegreeEqEval d - natDegreeEqEval b) = 4 • natDegreeEqEval b₄ - 4 • (natDegreeEqEval b + natDegreeEqEval b₄ - natDegreeEqEval d) := by module
      rw [this]
      exact sub_mem (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem four_ne_zero b₄) (nsmul_mem hd 4)
    · show ‖ι (θ (natDegreeEqEval b'))‖ ≤ ‖ι (θ (natDegreeEqEval d))‖
      rw [hToLexIdentity, hToLexIdentity]
      by_cases z : y b' = 0
      · simp [z]
      · exact (hl b' d z (hToLexIdentity d ▸ d₀)).le
  obtain ⟨F, _, _, E', θ', hPrimRed, hEqInProof_40, prim', red⟩ := PrimeMatrixCondition_11.mulIdentity_1192 minpolyIdentity t (r := 8) (by norm_num) dvd_rfl valuationLtOne
  have natDegreeEqQ (x : ZmultiplesCarrier (Fin g)) (b : toLexInProof (Fin g) 4) : valuationIdentity_18 4 Ω b (existsEncArr x) = c * e (subIffIdeal 4 E θ x b) := by
    rw [← lab_2.inlIdentityEqMul minpolyIdentity]
    rw [valuationIdentity_18, belowEqIsLeft h.1]
    rfl
  have key (b) : σ c * e (γ (subIffIdeal 4 E θ a b)) = κ * c * e (subIffIdeal 4 E θ a' b) := by
    have := congrFun hκ b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, natDegreeEqQ] at this
    rw [map_mul, hσ] at this
    rw [this, mul_assoc]
  have hAlgebraMapIdentity_44 : σ c ≠ 0 := (map_ne_zero σ).2 c₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, subIffIdeal 4 E θ a' b₀ ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) four_ne_zero (existsEncArr a'))
    refine ⟨b, fun z => o ?_⟩
    rw [lab_2.inlIdentityEqMul minpolyIdentity, z, map_zero, mul_zero, Pi.zero_apply]
  have e₀ : e (subIffIdeal 4 E θ a' b₀) ≠ 0 := (map_ne_zero e).2 hb₀
  have hw (b) : γ (subIffIdeal 4 E θ a b) = γ (subIffIdeal 4 E θ a b₀) / subIffIdeal 4 E θ a' b₀ * subIffIdeal 4 E θ a' b := by
    refine e.injective ?_
    rw [map_mul, map_div₀, div_mul_eq_mul_div, eq_div_iff e₀]
    refine mul_left_cancel₀ hAlgebraMapIdentity_44 ?_
    linear_combination e (subIffIdeal 4 E θ a' b₀) * key b - e (subIffIdeal 4 E θ a' b) * key b₀
  obtain ⟨c', hc'⟩ := red γ _ a a' f hw
  have z : (n : F) ≠ 0 := fun h0 => hn ((CharP.cast_eq_zero_iff F p n).1 h0)
  have o : n • ((a : ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)) - a') = 0 := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hna
  exact QuotientAddGroup.eq_iff_sub_mem.1
    (subgroupInProof_4.inj hPrimRed (valueNeZero_121 (F := F) t) hEqInProof_40 prim' z o (c := c') (funext fun b => hc' b))

end ExplicitAbelianVarieties.ThetaHeights
