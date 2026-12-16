import P.PureShimuraBounds.CongruenceSpans.DifferentialRatFunc

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open PureShimura.GradedRingModels Matrix Polynomial
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'}
theorem fieldRangeIffSurjective {χ : κ' →+* κ} : TotalDegreeTopCondition χ.fieldRange ⊤ 1 ↔ Function.Surjective χ := by
  refine ⟨fun ⟨_, b, h⟩ y => ?_, fun h => ⟨le_top, fun _ => 1, fun y _ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => ⟨y, h y⟩, (Fin.sum_univ_one _).trans (mul_one y)⟩⟩⟩
  have k : ∀ y, ∃ c, χ c * b 0 = y := fun y => ((Submodule.mem_span_range_iff_exists_fun _).1 (h y trivial)).elim fun c e =>
    (c 0).2.imp fun a q => by rw [q, ← e, Fin.sum_univ_one]; rfl
  obtain ⟨⟨c, e⟩, c', rfl⟩ := k 1, k y
  exact ⟨c' / c, by rw [map_div₀, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]⟩
theorem bMemO {A : Type} [CommRing A] (r : A →+* κ) {b : κ} : r.IsIntegralElem b ↔ ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → b ∈ O :=
  let _ := r.toAlgebra
  ⟨fun h O => distLeAdd.T.fMemO h O, distLeAdd.T.isIntegralAdjoin_2⟩
theorem valuationBound {ι : Type} [Fintype ι] (O : ValuationSubring κ) (u : ι → κ) (h : ∃ i, u i ≠ 0) {y : κ} (e : O.valuation y = 1) :
    ∃ l, u l ≠ 0 ∧ O.valuation (u l * (y / u l)) = 1 ∧ ∀ i, u i * (y / u l) ∈ O :=
  (evalIff O u h).imp fun l a => ⟨a.1, by rwa [mul_div_cancel₀ _ a.1], fun i => by
    rw [mul_div_left_comm]; exact mul_mem (valuationIffCoeff.1 e).2.1 (a.2 i)⟩

theorem addGtCard (G : TwoFamGenSymData m V p) (R : mvPowerSeries r) (cp : m.DifferentiableExpCondition_2 V) {j : ℕ} {b : κ} (d : mvPowerSeries_7 r j b)
    (h : ∀ c ∈ m.χ, ∀ I, ∃ (N : ℕ) (a : m.A V ⊤), r ⟨_, arithmeticMemR G c I⟩ ^ N * b = r a) : r.IsIntegralElem b := (bMemO r).2 fun O o => by
  obtain ⟨l, analyticAtInProof, l1, l2Impl⟩ := valuationBound O (fun i => r (onePointSubfield m V i)) (iffMapNeZeroIffMulIdentity R G) (map_one _)
  obtain ⟨c, hc, I, k, -⟩ := valuationIdentity_42 G cp (.id κ) _ (fun a _ => o a) l2Impl l l1
  obtain ⟨N, a, e⟩ := h c hc I
  have := linearIndependentGtSubmodule (O := O.toSubring) (.id κ) _ (fun a _ => o a) l2Impl a
  rw [(addBoundEqMonomial_2 R).1 d a (_ ^ N) (by rw [map_pow, mul_comm, e]), eval₂_mul, mul_comm, map_pow, eval₂_pow, eval₂_monomial] at this
  simpa [mul_assoc, analyticAtInProof] using mul_mem (aInProof (by rw [map_pow, k, one_pow]) this) (pow_mem (o (onePointSubfield m V l)) j)

theorem aevalDistinct_2 (fractionRingAlgebraMap : ProConditionValuationSubring) (finrankEqProd : PtsTailGtCondition) : SpanAdjoinCondition := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp hMonicCharpolyIdentity χ g
  have ForAllDataPrimeCondition := fun c hc I => fractionRingAlgebraMap T m m V p κ κ r r G G R R can c hc I ⟨_, arithmeticMemR G c I⟩ rfl
  obtain ⟨c₀, hc₀, I₀, h₀⟩ := aIdentity_15 G R
  obtain ⟨c₁, hc₁, I₁, h₁⟩ := aIdentity_15 G' R'
  obtain ⟨D₀, d₀⟩ := ForAllDataPrimeCondition c₀ hc₀ I₀ h₀
  obtain ⟨D₁, d₁⟩ := fractionRingAlgebraMap T m' m' V p κ' κ' r' r' G' G' R' R' can c₁ hc₁ I₁ _ rfl h₁
  have j₀ := right_ne_zero_of_mul (right_ne_zero_of_mul (topMembershipIdentity (r := r) G c₀ I₀ ▸ h₀))
  have j₁ := (_root_.map_ne_zero χ).2 (right_ne_zero_of_mul (right_ne_zero_of_mul (topMembershipIdentity (r := r') G' c₁ I₁ ▸ h₁)))
  obtain ⟨θ, e₀⟩ : ∃ θ, θ = r ⟨_, topMembership G I₀⟩ * (of fun i b => D₀ i (χ (r' (onePointSubfield m' V (I₁ b))))).det ^ T.k / χ (r' ⟨_, topMembership G' I₁⟩) :=
    ⟨_, rfl⟩
  have key : ∀ {c I D}, KillKillData p r c I D → ∀ I', θ * χ (r' ⟨_, topMembership G' I'⟩) =
      r ⟨_, topMembership G I⟩ * (of fun i b => D i (χ (r' (onePointSubfield m' V (I' b))))).det ^ T.k := fun {c I D} d I' => by
    have a := chartAtEqFderiv d (.id κ) D₀ fun b => χ (r' (onePointSubfield m' V (I' b)))
    simp only [RingHom.id_apply] at a
    rw [d₁.jac I' ⟨_, topMembership G' I₁⟩ _ rfl rfl, d₀.jac I ⟨_, topMembership G I₀⟩ _ rfl rfl, mul_assoc, ← mul_pow, ← a, chartAtEqFderiv d₁ χ D₀, map_mul,
      ← mul_assoc, e₀, div_mul_cancel₀ _ j₁, map_pow, mul_pow, mul_assoc]
  have groupInProof_4 : mvPowerSeries_7 r 0 θ := e₀ ▸ eqOrNeDivZero (addAddAddCommMapMul (zeroAddAddAddAddComm (matrixInProof_181 I₀)) (zero_mul T.k ▸ recPowSucc (detInProof_12 fun i b =>
    lamDifferential d₀ G R hc₀ h₀ (g.1 _) i) T.k)) (lamMatrix_2 R g (zeroAddAddAddAddComm (matrixInProof_181 I₁)))
  refine ⟨θ, ?_, groupInProof_4, fun j => addGtCard G R cp (addAddAddCommMapMul groupInProof_4 (g.1 j)) fun c hc I => (finrankEqProd T m m V p κ κ r r G G R R c hc I _ rfl _
    fun O o u f => ?_).elim fun N a => ⟨_, a⟩⟩
  · choose u hu using fun b => fieldRangeIffSurjective.1 g.2.1 (r (onePointSubfield m V (I₀ b)))
    have := chartAtEqFderiv d₁ χ D₀ u
    simp only [hu, d₀.dual, det_one] at this
    exact e₀ ▸ div_ne_zero (mul_ne_zero j₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one this.symm))) j₁
  obtain ⟨D, d⟩ := ForAllDataPrimeCondition c hc I (valuationIffCoeff.1 u).1
  have uniformPointsSucc : ∀ i a, D i (r a) ∈ O := fun i a => (d.reg i a ⟨_, arithmeticMemR G c I⟩ rfl).elim fun N ⟨b, e, _⟩ =>
    aInProof (by rw [map_pow, u, one_pow]) (e ▸ o b)
  have hMem_40 : ∀ i, ∀ y ∈ O, D i y ∈ O := fun i y a => by
    obtain ⟨b, b', b1Impl, b2Impl⟩ := f y a
    have := uniformPointsSucc i b
    rw [← b2Impl, Derivation.leibniz] at this
    exact aInProof b1Impl (by simpa using sub_mem this (mul_mem a (uniformPointsSucc i b')))
  rw [topMembershipIdentity G] at u
  obtain ⟨l, analyticAtInProof, l1, l2Impl⟩ := valuationBound O (fun i => χ (r' (onePointSubfield m' V i))) ((iffMapNeZeroIffMulIdentity R' G').imp fun _ => (_root_.map_ne_zero χ).2)
    (valuationIdentity_13 (o _) (o _) (valuationIdentity_13 (o _) (mul_mem (o _) (o _)) u).2).1
  have t0 : mvPowerSeries_7 r 0 _ := eqOrNeDivZero (zeroAddAddAddAddComm (a := onePointSubfield m V (I 0)) (m.z1Impl _)) (g.1 l)
  generalize r (onePointSubfield m V (I 0)) / χ (r' (onePointSubfield m' V l)) = t at l1 l2Impl t0
  obtain ⟨-, -, I', -, k⟩ := valuationIdentity_42 G' hMonicCharpolyIdentity χ t (fun a c => (g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim fun b e => e.2 ▸ o b) l2Impl l l1
  refine aInProof k ?_
  convert mul_mem (mul_mem (l2Impl j) (o ⟨_, topMembership G I⟩)) (pow_mem (univMembership (A := of fun i b => D i (χ (r' (onePointSubfield m' V (I' b))) * t))
    fun i b => hMem_40 i _ (l2Impl _)) T.k) using 1
  rw [detIdentity_52 d t0 fun b => g.1 _]
  linear_combination t ^ (T.k * (T.n + 1) + 1) * χ (r' (onePointSubfield m' V j)) * key d I'

end PureShimura.IntegralExpansions.P
