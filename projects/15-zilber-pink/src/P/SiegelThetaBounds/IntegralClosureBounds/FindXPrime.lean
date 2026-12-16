import P.SiegelThetaBounds.IntegralClosureBounds.ResidualByPow
import P.SiegelThetaBounds.ThetaMapImages.ValuationValuationSubring
import P.SiegelThetaBounds.IntegralClosureBounds.TrivSqZeroExtAevalEquiv

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.IsPrimeMvPolynomialCondition
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds PureShimura.N
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {O V : ValuationSubring L}

theorem isAlgebraicFieldSubring : CharZeroIsAlgClosedCondition_17 := by
  intro σ L F _ _ _ _ _ T E φ ψ hT h
  have := hT.isAlgebraic_field
  have m : ∀ g : L ≃ₐ[E] L, ∀ a ∈ subringInProof_15 T, g a ∈ subringInProof_15 T := fun g a => subringMembership_9 (g : L →+* L) (commutesSubgroupEquivEq (g.restrictScalars (submoduleMatrix_5 T)))
  obtain ⟨g, hg⟩ := matrixZModIdentity_16 (K := E) m φ ψ fun b ⟨c, e⟩ => h b (e ▸ c.2)
  exact ⟨g.restrictScalars _, fun a ha => g.commutes ⟨a, ha⟩, fun a ha =>
    (valInProof φ (m g a ha)).trans ((hg ⟨a, ha⟩).symm.trans (valInProof ψ ha).symm)⟩

theorem lNeCard [Nonempty σ] (π : MvPolynomial σ ℤ) (hπ : Prime π) : ∃ x : ℕ → MvPolynomial σ ℤ, ∀ m n, π ∣ x m - x n → m = n := by
  classical
  by_cases h : ∃ c, π = C c
  · obtain ⟨c, rfl⟩ := h
    obtain ⟨i⟩ := ‹Nonempty σ›
    refine ⟨fun m => X i ^ m, fun m n d => by_contra fun ne => hπ.not_dvd_one ?_⟩
    have := (C_dvd_iff_dvd_coeff _ _).1 d (Finsupp.single i m)
    rw [coeff_sub, coeff_X_pow, coeff_X_pow, if_pos rfl, if_neg fun e => ne (Finsupp.single_injective i e).symm, sub_zero] at this
    exact C_1 (σ := σ) (R := ℤ) ▸ map_dvd C this
  · refine ⟨fun m => C m, fun m n d => by_contra fun ne => h ?_⟩
    rw [← map_sub, dvd_C_iff_exists (sub_ne_zero.2 (Nat.cast_injective.ne ne))] at d
    exact d.imp fun _ h => h.2

theorem pderivEqTotalDegree [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (i : σ) :
    ∃ δ : Derivation ℤ L L, ∀ x, δ (mvPolynomialInProof_8 T x) = mvPolynomialInProof_8 T (pderiv i x) := by
  obtain ⟨δ, h⟩ := submoduleInProof_66.existsDerivation_5 σ L T hT fun k => mvPolynomialInProof_8 T (pderiv i (X k))
  refine ⟨δ, fun x => ?_⟩
  induction x using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, eq_intCast, map_intCast, δ.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, δ.leibniz, hp, pderiv_mul, map_add, map_mul, map_mul, show mvPolynomialInProof_8 T (X k) = T k from aeval_X _ _, h,
      smul_eq_mul, smul_eq_mul]
    ring

theorem top [Fintype σ] (𝔟 : Ideal (MvPolynomial σ ℤ)) (h : ∀ i, ∀ x ∈ 𝔟, pderiv i x ∈ 𝔟) (d : ℕ) : ∀ (ν : σ →₀ ℕ), ∀ P ∈ 𝔟,
    ν.degree = d → (∀ μ, P.coeff μ ≠ 0 → μ.degree ≤ d) → C ((∏ i, (ν i).factorial : ℕ) * P.coeff ν) ∈ 𝔟 := by
  classical
  induction d with
  | zero =>
    intro ν P m e H
    obtain rfl := (Finsupp.degree_eq_zero_iff ν).1 e
    convert m
    ext μ
    rw [coeff_C]
    split_ifs with c
    · simp [← c]
    · exact (by_contra fun n => c ((Finsupp.degree_eq_zero_iff μ).1 (Nat.le_zero.1 (H μ n))).symm : P.coeff μ = 0).symm
  | succ d ih =>
    intro ν P m e H
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show ν ≠ 0 by rintro rfl; simp at e)
    obtain ⟨ν, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
      ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    have dg : ∀ μ : σ →₀ ℕ, (μ + Finsupp.single i 1).degree = μ.degree + 1 := fun μ => by simp
    have := ih ν _ (h i P m) (Nat.succ_injective ((dg ν).symm.trans e)) fun μ n => Nat.le_of_succ_le_succ
      ((dg μ).ge.trans (H _ (left_ne_zero_of_mul (coeff_pderiv P μ ▸ n))))
    convert this using 2
    rw [coeff_pderiv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_congr rfl fun k hk => show ((ν + Finsupp.single i 1 : σ →₀ ℕ) k).factorial = (ν k).factorial by
        simp [Finset.ne_of_mem_erase hk], Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
    push_cast
    ring

theorem isAlgebraicFieldCoeffMembership : ForAllDataValuationSubringCondition := by
  intro σ L _ _ _ _ _ T hT V g η Q ν hV hg u e dg
  have := hT.isAlgebraic_field
  obtain ⟨𝔟, h1, h2, h3⟩ := coeffMembership (subfieldClosureSubfield hT.1) lNeCard (aevalMemAdjoin V hV) hg
  have := h1 _ (top 𝔟 (fun i x m => (pderivEqTotalDegree hT i).elim fun δ h => h2 δ (fun x => ⟨_, h x⟩) x m _ (h x)) _ ν _
    (h3 η (bMembership_10.2 u) Q e) dg fun μ n => le_totalDegree (mem_support_iff.2 n))
  rwa [eq_intCast, map_intCast] at this

omit [CharZero L] in
theorem intermediateFieldInProof.over {i : σ} (h : intermediateFieldInProof (mvPolynomialInProof_8 T) V O) (l : O.valuation (T i) < 1) : Over (mvPolynomialInProof_8 T) (X i) O := by
  obtain ⟨π, hπ, o⟩ := h.1
  exact fun x => ⟨(o x).1, (o x).2.trans (hπ.associated_of_dvd X_prime ((o (X i)).2.1 (by simpa using l))).dvd_iff_dvd_left⟩
omit [CharZero L] in
theorem intermediateFieldInProof.inrFIff (h : intermediateFieldInProof (mvPolynomialInProof_8 T) V O) {a : L} (ha : a ∈ subringInProof_15 T) : a ∈ O := let ⟨_, _, o⟩ := h.1
  (isIntegralIffPolynomial _).1 (subringIffIsIntegralElem.1 ha) O fun x => (o x).1

theorem valuationIdentity_231 [Fintype σ] [Nonempty σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {i : σ} {δ : Derivation ℤ L L}
    (hδ : ∀ x, δ (mvPolynomialInProof_8 T x) = mvPolynomialInProof_8 T (pderiv i x)) (h : Over (mvPolynomialInProof_8 T) (X i) O) {φ : L} (p0 : φ ≠ 0) {A : ℕ} (m : φ ∈ O)
    (u : SubalgebraValuationSubringCondition_5 (submoduleMatrix_5 T) (mvPolynomialInProof_8 T) O φ) (m' : T i ^ A / φ ∈ O) :
    ∃ a ≤ A, O.valuation φ = O.valuation (T i) ^ a ∧ O.valuation (T i * δ φ / φ - a) < 1 := by
  classical
  have := hT.isAlgebraic_field
  have d := valuationInProof_10 hT.1 h
  have t0 : T i ≠ 0 := hT.1.ne_zero i
  have l : O.valuation (T i) < 1 := d.lt
  have d1 : δ (T i) = 1 := by simpa using hδ (X i)
  have D : ∀ b ∈ O, SubalgebraValuationSubringCondition_5 (submoduleMatrix_5 T) (mvPolynomialInProof_8 T) O b → O.valuation (T i * δ b) ≤ O.valuation (T i) := fun b hb u => by
    rw [map_mul]
    exact mul_le_of_le_one_right' (comapIffValuation_5 (aevalEqPolynomial (subfieldClosureSubfield hT.1) X_prime h (lNeCard _ X_prime).choose_spec δ
      (fun x => hδ x ▸ (h _).1) hb u))
  have key : ∀ b, b ≠ 0 → SubalgebraValuationSubringCondition_5 (submoduleMatrix_5 T) (mvPolynomialInProof_8 T) O b → ∀ (e : ℕ) (k : ℤ), O.valuation b ^ e = O.valuation (T i) ^ k →
      O.valuation (e * (T i * δ b / b) - k) < 1 := fun b b0Impl u e k he => by
    have v := powEqOne_3 t0 he
    have := (D _ (O.mem_of_valuation_le_one _ v.le) fun g hg => by
      rw [map_mul, map_pow, map_zpow₀, u g hg, commutesSubgroupEquivEq]).trans_lt l
    rwa [eq_div_of_mul_eq b0Impl (powIdentity_172 δ b0Impl t0 e k), d1, show T i * (b ^ e * T i ^ (-k) * (e * δ b - k * (1 / T i) * b) / b) =
      b ^ e * T i ^ (-k) * (e * (T i * δ b / b) - k) by field_simp, map_mul, v, one_mul] at this
  have n1 : φ / T i ^ (A + 1) ∉ O := fun n => l.ne (rangeIdentity_18 (O.mem_of_valuation_le_one _ l.le) (by
    convert mul_mem m' n using 1
    rw [pow_succ]
    field_simp) t0)
  have ex : ∃ a, φ / T i ^ (a + 1) ∉ O := ⟨A, n1⟩
  have m1 : φ / T i ^ Nat.find ex ∈ O := by
    obtain e | ⟨a, e⟩ := (Nat.find ex).eq_zero_or_eq_succ_pred.imp_right fun e => (⟨_, e⟩ : ∃ a, Nat.find ex = a + 1)
    · rwa [e, pow_zero, div_one]
    · exact e ▸ not_not.1 (Nat.find_min ex (e ▸ a.lt_succ_self))
  have n2Impl := Nat.find_spec ex
  have b0Impl := div_ne_zero p0 (pow_ne_zero (Nat.find ex) t0)
  have ub : SubalgebraValuationSubringCondition_5 (submoduleMatrix_5 T) (mvPolynomialInProof_8 T) O (φ / T i ^ Nat.find ex) := fun g hg => by rw [map_div₀, map_pow, u g hg, commutesSubgroupEquivEq]
  have v0 := O.valuation.ne_zero_iff.2 t0
  have e : O.valuation φ = O.valuation (T i) ^ Nat.find ex := by
    rw [← div_eq_one_iff_eq (pow_ne_zero _ v0), ← map_pow, ← map_div₀]
    rw [pow_succ, ← div_div] at n2Impl
    generalize φ / T i ^ Nat.find ex = b at m1 n2Impl b0Impl ub
    obtain ⟨e, k, e1, -, he⟩ := d.valuationIdentity (Algebra.IsIntegral.isIntegral b) b0Impl
    have l1 : O.valuation (e * (T i * δ b / b)) < 1 := by
      rw [← O.valuation_le_one_iff, not_le, map_div₀, one_lt_div₀ (zero_lt_iff.2 v0)] at n2Impl
      rw [map_mul, map_div₀]
      exact mulStrictBound (oneBound_41 _ e) ((div_lt_one₀ (zero_le.trans_lt n2Impl)).2 ((D b m1 ub).trans_lt n2Impl))
    have := O.valuation.map_sub_lt l1 (key b b0Impl ub e k he)
    rw [sub_sub_cancel] at this
    rw [show k = 0 from by_contra fun n => this.ne (valuationLeOne_16 d.nat n), zpow_zero] at he
    exact (pow_eq_one_iff_of_nonneg zero_le (Nat.one_le_iff_ne_zero.1 e1)).1 he
  exact ⟨_, Nat.find_min' ex n1, e, by simpa using key φ p0 u 1 (Nat.find ex) (by rw [pow_one, zpow_natCast, e])⟩

theorem isAlgebraicFieldIntermediateField : ForAllDataValuationSubringCondition_5 := by
  intro σ L _ _ _ _ _ T hT i V φ A hV p0 hA u m
  have := hT.isAlgebraic_field
  obtain ⟨δ, hδ⟩ := pderivEqTotalDegree hT i
  have c : ∀ O, intermediateFieldInProof (mvPolynomialInProof_8 T) V O → O.valuation (T i) = 1 → O.valuation φ = 1 := fun O t e => rangeIdentity_18 (u O t).1
    (rMemOnePoint (w := T i ^ A) (by rw [map_pow, e, one_pow]) (div_eq_mul_inv _ φ ▸ m O t)) p0
  have F := fun O t l => valuationIdentity_231 hT hδ (intermediateFieldInProof.over t l) p0 (u O t).1 (u O t).2 (m O t)
  obtain ⟨w, i1Impl, w1Impl, i2Impl⟩ := isIntegralEqMul (subfieldClosureSubfield hT.1) (aevalMemAdjoin V hV) (f := T i * δ φ / φ) fun O t => by
    obtain e | l := (comapIffValuation_5 (intermediateFieldInProof.inrFIff t (subringMembership_6 T i))).eq_or_lt
    · refine rMemOnePoint (c O t e) ?_
      rw [mul_div_cancel₀ _ p0]
      exact mul_mem (intermediateFieldInProof.inrFIff t (subringMembership_6 T i)) (bMembership_10.1 (valueEqZero_241 (subfieldClosureSubfield hT.1) lNeCard (fun x => ⟨_, hδ x⟩) (bMembership_10.2 u)) O t).1
    · obtain ⟨a, -, -, h⟩ := F O t l
      exact isOpenMemTarget h (natCast_mem O a)
  have G : ∀ O (a : ℕ), intermediateFieldInProof (mvPolynomialInProof_8 T) V O → O.valuation (T i * δ φ / φ - a) < 1 → V.valuation (T i * δ φ / φ - a) < 1 :=
    fun O a t l => by
      have := t.2 (w * (T i * δ φ / φ - a)) (mul_sub w _ _ ▸ i2Impl.sub _ (i1Impl.mul _ (subringIffIsIntegralElem.1 (natCast_mem _ a))))
        (map_mul O.valuation _ _ ▸ mulStrictBound (comapIffValuation_5 (intermediateFieldInProof.inrFIff t (subringIffIsIntegralElem.2 i1Impl))) l)
      rwa [map_mul, w1Impl, one_mul] at this
  have U : ∀ (x : L) (a b : ℕ), b ≤ A → V.valuation (x - a) < 1 → V.valuation (x - b) < 1 → b ≤ a := fun x a b hb h h' =>
    not_lt.1 fun l => by
      obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) ((Nat.sub_le _ _).trans hb)
      have := V.valuation.map_sub_lt h h'
      rw [sub_sub_sub_cancel_left, ← Nat.cast_sub l.le] at this
      rw [hq, mul_comm, Nat.cast_mul, map_mul] at hA
      exact (mulStrictBound (oneBound_41 _ q) this).ne hA
  by_cases ex : ∃ O, intermediateFieldInProof (mvPolynomialInProof_8 T) V O ∧ O.valuation (T i) < 1
  · obtain ⟨O, t, l⟩ := ex
    obtain ⟨a, ha, -, h⟩ := F O t l
    refine ⟨a, ha, fun O' t' => ?_⟩
    obtain e | l := (comapIffValuation_5 (intermediateFieldInProof.inrFIff t' (subringMembership_6 T i))).eq_or_lt
    · rw [c O' t' e, e, one_pow]
    · obtain ⟨b, hb, e, h'⟩ := F O' t' l
      rwa [(U _ b a ha (G _ _ t' h') (G _ _ t h)).antisymm (U _ a b hb (G _ _ t h) (G _ _ t' h'))]
  · exact ⟨0, A.zero_le, fun O t => (c O t ((comapIffValuation_5 (intermediateFieldInProof.inrFIff t (subringMembership_6 T i))).eq_or_lt.resolve_right fun l => ex ⟨O, t, l⟩)).trans
      (pow_zero _).symm⟩

end PureShimura.H.IsPrimeMvPolynomialCondition
