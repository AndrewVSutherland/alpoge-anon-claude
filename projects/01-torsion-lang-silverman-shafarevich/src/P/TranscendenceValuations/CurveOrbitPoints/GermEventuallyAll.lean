import P.TranscendenceValuations.CurveOrbitPoints.TransitionMap2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl modularFormCard valueGroupInProof Over)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition CharZeroValuationSubringCondition_3 matrixInProof_44)
noncomputable section
variable {ι τ : Type}

theorem subtypeEqP {k : Type} [Field k] {k₀ : Subfield k} {P : MvPolynomial τ k} (h : subalgebraInProof k₀ P) :
    ∃ P₀ : MvPolynomial τ k₀, map k₀.subtype P₀ = P :=
  ⟨∑ α ∈ P.support, monomial α ⟨_, h α⟩, by rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm⟩
theorem isAlgClosedInProof_8 {k : Type} [Field k] [IsAlgClosed k] {k₀ : Subfield k} (h : IsAlgebraicSubfieldCondition k₀) : IsAlgClosed k₀ :=
  .of_exists_root _ fun p m i => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k p (Polynomial.degree_pos_of_irreducible i).ne'
    exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ k).injective
      ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩
theorem valuationLePow_15 {R Ω : Type} [CommRing R] [Field Ω] (O : ValuationSubring Ω) (ρ : R →+* Ω) {A : MvPolynomial τ R} {M : ℕ}
    (h : A.IsHomogeneous M) {y : τ → Ω} {a b : O.ValueGroup} (ha : ∀ α ∈ A.support, O.valuation (ρ (A.coeff α)) ≤ a)
    (hb : ∀ i, O.valuation (y i) ≤ b) : O.valuation (eval₂ ρ y A) ≤ a * b ^ M := by
  rw [eval₂_eq]
  refine O.valuation.map_sum_le fun α s => ?_
  rw [map_mul, map_prod, ← h (mem_support_iff.1 s), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (ha α s) (Finset.prod_le_prod' fun i _ => by simpa using pow_le_pow_left' (hb i) (α i))
theorem sumIdentity_523 {K : Type} [Field K] (s : Finset τ) (a : τ → Germ filterInProof_6 K) :
    ∀ᶠ n in filterInProof_6, residueEqZero (∑ i ∈ s, a i) n = ∑ i ∈ s, residueEqZero (a i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using cardInProof_23
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, addIdentity_170 (a i) (∑ i ∈ s, a i)] with n x y using y.trans (congrArg _ x)
variable [Fintype ι]
theorem filterUpwardsEventuallyAllEq_2 {K : Type} [Field K] (g : Matrix ι ι (Germ filterInProof_6 K)) (z : ι → Germ filterInProof_6 K) :
    ∀ᶠ n in filterInProof_6, inlIdentity n (g *ᵥ z) = g.map (residueEqZero · n) *ᵥ inlIdentity n z := by
  filter_upwards [eventually_all.2 fun i => sumIdentity_523 Finset.univ fun j => g i j * z j,
    eventually_all.2 fun i => eventually_all.2 fun j => mulIdentity_94 (g i j) (z j)] with n x y
  exact _root_.funext fun i => (x i).trans (Finset.sum_congr rfl fun j _ => y i j)
theorem aevalEqDet {K : Type} [Field K] [DecidableEq ι] {g : Matrix ι ι (Germ filterInProof_6 K)} (h : g.det ≠ 0) :
    ∀ᶠ n in filterInProof_6, (g.map (residueEqZero · n)).det ≠ 0 := by
  refine (filterInProof_18 (p := fun n x => x ≠ 0 → g.map (residueEqZero · n) *ᵥ x ≠ 0) fun y => ?_).mono fun n a b =>
    (exists_mulVec_eq_zero_iff.2 b).elim fun x c => a x c.1 c.2
  rcases eq_or_ne y 0 with rfl | y0Impl
  · exact (cardInProof_23 (K := K)).mono fun n a b => absurd (_root_.funext fun _ => a) b
  · filter_upwards [valueNeZero_10 fun z => h (exists_mulVec_eq_zero_iff.1 ⟨y, y0Impl, z⟩), filterUpwardsEventuallyAllEq_2 g y] with n a b _ using b ▸ a
theorem aevalEqAlgebraMap_14 {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L] {F G : ι → MvPolynomial ι k} {g : Matrix ι ι k}
    (h : ∀ y, matrixInProof_44 F (g *ᵥ y) = g *ᵥ matrixInProof_44 G y) (z : ι → L) :
    (fun i => aeval (g.map (algebraMap k L) *ᵥ z) (F i)) = g.map (algebraMap k L) *ᵥ fun i => aeval z (G i) := by
  have k1Impl : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : ι → MvPolynomial ι k),
      (fun i => aeval z (∑ j, C (g i j) * A j)) = g.map (algebraMap k L) *ᵥ fun j => aeval z (A j) :=
    fun L _ _ z A => _root_.funext fun i => by simp [mulVec, dotProduct]
  have k2Impl : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : MvPolynomial ι k),
      aeval (g.map (algebraMap k L) *ᵥ z) A = aeval z (bind₁ (fun i => ∑ j, C (g i j) * X j) A) := fun L _ _ z A => by
    rw [aeval_bind₁, k1Impl]; simp only [aeval_X]
  rw [← k1Impl]
  exact _root_.funext fun i => (k2Impl L z _).trans (congrArg _ (MvPolynomial.funext fun y =>
    (k2Impl k y _).symm.trans ((congrFun (h y) i).trans (congrFun (k1Impl k y G) i).symm)))

theorem affineHeightBound_12 {D : ℕ → ℕ} {w : ℕ → ℝ} (p : ElimInrCondition_2 D w) {R : Type} [Field R] [IsAlgClosed R] (ρ : R →+* Q)
    (hρ : ∀ a, ρ a ∈ relIndexIdentity D w) (G : ι → MvPolynomial ι R) {e : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : ι → R, (∀ i, eval y (G i) = 0) → y = 0) (z : ι → Q) : ∃ c : ℕ, ∀ᶠ n in filterInProof_6,
      e * affineHeightImpl (inlIdentity n z) ≤ affineHeightImpl (inlIdentity n fun i => eval₂ ρ z (G i)) + c * (D n : ℝ) ^ c * w n := by
  classical
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (congrArg (_ * ·) (ValuationHeightToolkit.affineHeightEqZero (residueEqZero 0 n))).trans_le (by simpa using ValuationHeightToolkit.affineHeightNonneg _)⟩
  obtain ⟨M, q, q1Impl, q2Impl⟩ := FunctionFieldHeights.natDegreeEqZMod G e hG h
  obtain ⟨ι', _, x, ⟨c, a1⟩, ⟨i₁, a2⟩, a3⟩ := pointsNeMvPolynomial p
    (Finset.univ.biUnion fun j : ι × ι => (q j.1 j.2).support.image fun α => ρ ((q j.1 j.2).coeff α)) fun a s => by
      obtain ⟨_, -, s⟩ := Finset.mem_biUnion.1 s
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 s
      exact (iffSubfieldSubsetClosure p).1 (hρ _)
  have q3Impl : ∀ l, z l ^ (M + e) = ∑ i, eval₂ ρ z (q l i) * eval₂ ρ z (G i) := fun l => by
    simpa only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X] using (congrArg (eval₂ ρ z) (q2Impl l)).symm
  obtain ⟨u, hu⟩ : ∃ u : ι → Q, ∀ i, eval₂ ρ z (G i) = u i := ⟨_, fun _ => rfl⟩
  simp only [hu] at q3Impl ⊢
  obtain ⟨l₀, analyticAtInProof⟩ := Function.ne_iff.1 z0
  have u0 : u ≠ 0 := fun s => pow_ne_zero (M + e) analyticAtInProof (by simp [q3Impl, s])
  obtain ⟨B, hB⟩ := aevalEqPolynomial_2.affineHeightBound_5 z (fun j : ι' × ι => x j.1 * u j.2) z0 e 1 one_ne_zero fun O _ => by
    obtain ⟨l, -, hl : valueGroupInProof O z = O.valuation (z l)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun i => O.valuation (z i)
    obtain ⟨j, -, hj : valueGroupInProof O x = O.valuation (x j)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => O.valuation (x i)
    have b0Impl : 0 < valueGroupInProof O z := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 analyticAtInProof)).trans_le (valuationBound_34 O ⟨l₀, rfl⟩)
    rw [map_one, one_mul, pow_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos b0Impl M)
    rw [← pow_add]
    refine ((congrArg (· ^ (M + e)) hl).trans (map_pow _ _ _).symm).trans_le ?_
    rw [q3Impl]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (valuationLePow_15 O ρ (q1Impl l i) (fun α s => valuationBound_34 O (a3 _ (Finset.mem_biUnion.2 ⟨(l, i), Finset.mem_univ _,
      Finset.mem_image_of_mem _ s⟩))) fun i => valuationBound_34 O ⟨i, rfl⟩) le_rfl).trans ?_
    rw [hj, mul_right_comm, ← map_mul, mul_comm]
    exact mul_le_mul' le_rfl (valuationBound_34 O ⟨(j, i), rfl⟩)
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨c + b, ?_⟩
  filter_upwards [a1, hB, p, valueNeZero_10 (Function.ne_iff.2 ⟨i₁, a2.trans_ne one_ne_zero⟩ : x ≠ 0), valueNeZero_10 u0,
    eventually_all.2 fun i : ι' × ι => mulIdentity_94 (x i.1) (u i.2)] with n h s p x0 u0 r
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := powBoundInProof_75 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  have k := (congrArg affineHeightImpl (_root_.funext r)).trans (ValuationHeightToolkit.affineHeightIdentity_3 x0 u0)
  rw [Nat.cast_one, one_mul] at s
  exact le_trans s ((congrArg (· + B) k).trans_le (by change _ ≤ affineHeightImpl (inlIdentity n u) + _; linarith))

theorem CardSubMembershipCondition.top {δ n : ℕ} (d : CardSubMembershipCondition δ n) {g : Matrix (Fin 3) (Fin 3) AlgebraicClosureCarrier} (h : g.det ≠ 0) : ∃ z u : Fin 3 → AlgebraicClosureCarrier,
    n * (d.D : ℝ) ^ n * (d.τ + d.U / (δ : ℝ) ^ d.J) < affineHeightImpl z ∧ affineHeightImpl u ≤ affineHeightImpl z ∧ g *ᵥ u = d.f.up d.σ (g *ᵥ z) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 3) AlgebraicClosureCarrier, γ.1 = g := ⟨.mkOfDetNeZero g h, rfl⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun s => d.supportLeLog ⟨γ⁻¹, s⟩
  obtain ⟨⟨a, b, c, lt, e⟩, hy⟩ := Classical.not_imp.1 hy
  obtain ⟨j, j1Impl, j2Impl⟩ := (Finset.range b).exists_max_image (fun j => affineHeightImpl ((γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j] y))
    ⟨a, Finset.mem_range.2 lt⟩
  simp only [Finset.mem_range] at j1Impl j2Impl
  have k : ∀ v : Fin 3 → AlgebraicClosureCarrier, γ.1 *ᵥ ((γ⁻¹).1 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  refine ⟨_, (γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j + 1] y, (not_le.1 hy).trans_le (j2Impl 0 (by omega)), ?_,
    by rw [k, k, Function.iterate_succ_apply']⟩
  rcases (Nat.succ_le_of_lt j1Impl).eq_or_lt with rfl | s
  · rw [e, mulVec_smul]
    rcases eq_or_ne c 0 with rfl | c0
    · rw [zero_smul]
      exact (ValuationHeightToolkit.affineHeightEqZero 0).trans_le (ValuationHeightToolkit.affineHeightNonneg _)
    · exact (ValuationHeightToolkit.affineHeightIdentity _ c0).trans_le (j2Impl a lt)
  · exact j2Impl _ s

theorem haveIAlgebraMap : SubfieldAddSubmonoidCondition := fun δ S f hf => by
  refine ⟨S.subfieldInProof_92, fun ⟨g, G, g0Impl, hG, hProdMemIdentity, e⟩ => ?_⟩
  haveI := isAlgClosedInProof_8 S.subfieldInProof_92
  choose G₀ h₀ using fun i => subtypeEqP (hProdMemIdentity i)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) := ⟨_, rfl⟩
  have hValuePos_30 : γ.det ≠ 0 := fun s => g0Impl ((algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).injective
    (((algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).map_det g).trans ((congrArg det hγ).symm.trans (s.trans (map_zero _).symm))))
  choose! z u a1 a2 a3 using fun n => (S.d n).top (g := γ.map (residueEqZero · n))
  obtain ⟨Z, hZImpl⟩ := germIdentity z
  obtain ⟨c, hc⟩ := affineHeightBound_12 S.powGt_23 ((algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).comp S.subfieldInProof_5.subtype) (fun a => a.2) G₀
    (fun i => IsHomogeneous.of_map S.subfieldInProof_5.subtype.injective (h₀ i ▸ hG.hom i)) (fun y s => _root_.funext fun i =>
      Subtype.ext (congrFun (hG.hYEqZero (S.subfieldInProof_5.subtype ∘ y) fun j => by rw [← h₀, ← MvPolynomial.map_eval, s, map_zero]) i)) Z
  have k := aevalEqAlgebraMap_14 e Z
  rw [← hγ, show (fun i => aeval Z (G i)) = fun i => eval₂ ((algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).comp S.subfieldInProof_5.subtype) Z (G₀ i) from
    _root_.funext fun i => by rw [← h₀, aeval_def, eval₂_map]] at k
  generalize (fun i => eval₂ ((algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).comp S.subfieldInProof_5.subtype) Z (G₀ i)) = W at k hc
  have : ∀ᶠ n in filterInProof_6, False := by
    filter_upwards [hc, hZImpl, aevalEqDet hValuePos_30, filterUpwardsEventuallyAllEq_2 γ Z, filterUpwardsEventuallyAllEq_2 γ W, hf.2, cLeI c, S.powGt_23,
      eventually_all.2 fun i => S.aevalEqEval_9 (γ *ᵥ Z) (f.F i)] with n b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof phiInProof_2 aclInProof reindexFromBlocks
    have k1Impl : γ.map (residueEqZero · n) *ᵥ inlIdentity n W = γ.map (residueEqZero · n) *ᵥ u n := by
      rw [← pointSubmoduleLePow, ← k, a3 n b3Impl, ← b2Impl, ← b4Impl]
      exact _root_.funext fun i => (reindexFromBlocks i).trans (by rw [phiInProof, eval_map]; rfl)
    rw [b2Impl, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 b3Impl.isUnit) k1Impl] at b1Impl
    have d1 : (1 : ℝ) ≤ (S.d n).D := Nat.one_le_cast.2 aclInProof.1
    have d2 : (2 : ℝ) ≤ f.d := by exact_mod_cast hG.two
    have finsuppStrictBound := zero_le_one.trans aclInProof.2
    have : c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) ≤
      n * ((S.d n).D : ℝ) ^ n * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) := by gcongr
    have := mul_le_mul_of_nonneg_right d2 (ValuationHeightToolkit.affineHeightNonneg (z n))
    linarith [a1 n b3Impl, a2 n b3Impl]
  exact this.exists.elim fun _ => id

end
end ProjectiveDynamics.CurveOrbitUltraproduct
