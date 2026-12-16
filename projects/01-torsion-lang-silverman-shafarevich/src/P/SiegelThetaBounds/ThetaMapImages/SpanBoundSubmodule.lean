import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr
import P.SiegelThetaBounds.ThetaCharacteristics.TermMulNorm
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.InrInlCondition
open Matrix Complex Filter Topology SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.colIdentityMemValuationSubring
open MvPolynomial (eval C X aeval monomial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem mvPolynomialIdentity_13 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem isLocalRingIdentity (a2 : F.SubfieldCountableCondition_2) {K : Subfield ℂ} (hK : Countable K) {c : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K hK
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, u, rfl⟩; exact h σ u))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s1, -, ⟨L, _, l1, l2Impl⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s1 i), h _ (s1 j)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨y, e⟩ := IntermediateField.mem_bot.1 (l2Impl 0 1)
  exact (e.trans (div_one c)).subst (motive := (· ∈ K)) y.2

theorem supportCard_2 (a2 : F.SubfieldCountableCondition_2) : SubfieldCountableCondition_3 := by
  classical
  intro A κ _ Y θ K hK H k P
  induction hn : P.support.card using Nat.strong_induction_on generalizing P with | _ n ih =>
  intro h z
  subst hn
  have lt : ∀ {Q R : MvPolynomial κ ℂ} {m}, Q.support ⊆ P.support → R.support ⊆ P.support → m ∈ P.support →
      Q.coeff m = R.coeff m → (Q - R).support ⊂ P.support := fun a b c d => (Finset.ssubset_iff_of_subset
    ((MvPolynomial.support_sub _ _ _).trans (Finset.union_subset a b))).2 ⟨_, c, by simp [d]⟩
  have hs : ∀ {Q : MvPolynomial κ ℂ} (c : ℂ), Q.IsHomogeneous k → (c • Q).IsHomogeneous k := fun c =>
    (MvPolynomial.homogeneousSubmodule κ ℂ k).smul_mem c
  obtain rfl | ne := eq_or_ne P 0
  · exact zero_mem _
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 ne
  obtain ⟨Q, q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ : ∃ Q : MvPolynomial κ ℂ, P.coeff m • Q = P ∧ Q.coeff m = 1 ∧ Q.support ⊆ P.support ∧
      Q.IsHomogeneous k ∧ ∀ τ ∈ Y, eval (θ τ) Q = 0 := ⟨(P.coeff m)⁻¹ • P, smul_inv_smul₀ hm P, by simp [hm],
    MvPolynomial.support_smul, hs _ h, fun τ a => by simp [z τ a]⟩
  by_cases! c : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → MvPolynomial.map σ.toRingHom Q - Q = 0
  · exact q1Impl ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q4Impl, fun m => isLocalRingIdentity a2 hK fun σ a =>
      (MvPolynomial.coeff_map σ.toRingHom Q m).symm.trans (congrArg (·.coeff m) (sub_eq_zero.1 (c σ a))), q5⟩)
  obtain ⟨σ, a, c⟩ := c
  have r1 := lt ((MvPolynomial.support_map_subset σ.toRingHom Q).trans q3Impl) q3Impl (MvPolynomial.mem_support_iff.2 hm)
    (by simp [MvPolynomial.coeff_map, q2Impl])
  have r2 := (q4Impl.map σ.toRingHom).sub q4Impl
  have addBound : ∀ τ ∈ Y, eval (θ τ) (MvPolynomial.map σ.toRingHom Q - Q) = 0 := fun τ b => by
    obtain ⟨p, -, u, s, v, w⟩ := H σ.symm (fun y x => σ.symm_apply_eq.2 (a y x).symm) τ b
    have := q5 p u
    rw [w, mvPolynomialIdentity_13 q4Impl, mul_eq_zero, or_iff_right (pow_ne_zero k v)] at this
    rw [map_sub, q5 τ b, sub_zero, ← map_zero σ.toRingHom, ← this, MvPolynomial.map_eval]
    congr 2; funext i; simp
  generalize MvPolynomial.map σ.toRingHom Q - Q = R at *
  obtain ⟨j, hj⟩ := MvPolynomial.ne_zero_iff.1 c
  rw [← sub_add_cancel P ((P.coeff j / R.coeff j) • R)]
  exact add_mem (ih _ (Finset.card_lt_card (lt subset_rfl (MvPolynomial.support_smul.trans r1.1)
    (r1.1 (MvPolynomial.mem_support_iff.2 hj)) (by simp [hj]))) _ rfl (h.sub (hs _ r2)) fun τ b => by simp [z τ b, addBound τ b])
    (Submodule.smul_mem _ _ (ih _ (Finset.card_lt_card r1) R rfl r2 addBound))

theorem powEqI (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← powEqMul_4, Int.cast_natCast]
theorem mvPolynomialEqPow {M : ℕ} : mvPolynomialInProof_7 M = ex (1 / (8 * M ^ 2)) ^ 4 := by
  rw [mvPolynomialInProof_7, powEqI]; congr 1; push_cast; ring

theorem mvPolynomialAeval_10 (dq : SubfieldCountableCondition_3) (t0 : powerSeries) : SubringMvPolynomialCondition_3 := by
  rintro g M ⟨-, ⟨𝒯, ⟨M0, -, -, c, -, -, -, -, -, -, B⟩, hT⟩, g1, -⟩ c₀
  have hz := mvPolynomialEqPow (M := M)
  generalize ex (1 / (8 * M ^ 2)) = ζ at *
  let φ : MvPolynomial (Option (toLexInProof g M)) ℤ →+* MvPolynomial (toLexInProof g M) ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (toLexInProof g M) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (toLexInProof g M) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ pNeEval g | spanBound M τ c₀ ≠ 0}, RingHom.ker ((eval (matrixIdentity_3 M c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → eval (matrixIdentity_3 M c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ⟨T, t1, t2⟩ => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ pNeEval g, spanBound M τ c₀ ≠ 0 → eval (matrixIdentity_3 M c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have minInProof : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (minInProof c₀) (one_mem _)) fun τ _ b => by simp [matrixIdentity_3, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x ⟨T, (hT T).2 t1, Finset.prod_ne_zero_iff.2 t2⟩ fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (pNeEval g) (spanBound M) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          ((t0 g M M0 g1).1 σ (by rw [hz, map_pow, u ζ (Subfield.subset_closure rfl)]) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨q1Impl, q2Impl, q3Impl⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, hvImpl, w⟩ := Subfield.mem_closure_iff.1 (q2Impl m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v hvImpl, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (minInProof i) _)
    obtain ⟨b, b0Impl, -, b1Impl⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, b0Impl, b1Impl, b2Impl⟩ =>
        ⟨a * b, mul_ne_zero a0 b0Impl, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem b1Impl a1, add_mem (mul_mem b1Impl a2) (mul_mem a1 b2Impl)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at b1Impl
    have := hx _ b1Impl fun τ a _ => by
      rw [map_mul, show matrixIdentity_3 M c₀ τ = (spanBound M τ c₀)⁻¹ • spanBound M τ from funext fun _ => div_eq_inv_mul _ _, mvPolynomialIdentity_13 q1Impl,
        q3Impl τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left b0Impl
  replace one : s * spanBound M τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [matrixIdentity_3, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem addIdentity_159 {N : ℕ} {A : matrixSymplecticGroup g ℤ} (h : CoreCondition N A 1) (a : LtImpl g) : ∃ n, A *ᵥ a = a + (N : ℤ) • n := by
  choose B hB using h
  exact ⟨of B *ᵥ a, by rw [← smul_mulVec, ← show A - 1 = (N : ℤ) • of B from Matrix.ext hB, sub_mulVec, one_mulVec]; abel⟩
theorem addEqAevalIdentity_3 (τ : Pt g) (a n : LtImpl g) {N : ℕ} (h : 0 < N) : (polynomialMvPolynomial τ fun i => ((a + ((2 * N : ℕ) : ℤ) • n) i : ℚ) / N) =
    ex (aevalIdentity_2 n a / N) * polynomialMvPolynomial τ fun i => (a i : ℚ) / N := by
  have := addEqAevalIdentity_2 τ a ((2 : ℤ) • n) (Int.natCast_ne_zero.2 h.ne')
  rw [smul_smul, Int.cast_natCast, mul_comm (N : ℤ)] at this
  refine this.trans (congrArg (· * _) (mulOneMulRightCancelEq (2 * mvPolynomialPolynomial_3 n) ?_))
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  simp only [mvPolynomialPolynomial_3, aevalIdentity_2, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 : ℤ) _ 2, ← Finset.mul_sum]
  push_cast; field_simp; ring
def spanBoundSubmodule {M : ℕ} (c : toLexInProof g M) : LtImpl g := fun i => ((c i : ℕ) : ℤ)
theorem spanBoundIdentity_2 {M : ℕ} (τ : Pt g) (c : toLexInProof g M) : spanBound M τ c = polynomialMvPolynomial τ fun i => (spanBoundSubmodule c i : ℚ) / M := by simp [spanBound, spanBoundSubmodule]
theorem submoduleEqMul_2 (l : ℕ) (τ : Pt g) (a : LtImpl g) : submoduleInProof_74 (2 * l) τ a = polynomialMvPolynomial τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  rw [submoduleInProof_74]; congr 1; funext i; push_cast; ring

theorem castNeZeroNe_8 (l2Impl : TendstoFilterCondition) (subgroupInProof_2 : CoreConditionRingEquivCondition) : SubringSpanBoundCondition := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, g1, -⟩ σ c₀ τ hτ τ' hτ' h0 hz hr
  have ⟨M0, NumberFieldValuationCondition, _, c, _, _, _, _, _, _, B⟩ := lv
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u, mk, k, k1Impl, k2Impl⟩ := g1 σ τ hτ
  obtain ⟨r, k3⟩ := expIdentity_7 (k2Impl.symm.trans (show σ (mvPolynomialInProof_7 M) = mvPolynomialInProof_7 M by rw [mvPolynomialEqPow, map_pow, hz]))
  have k4 : k - 1 = (2 * M ^ 2 : ℕ) * r := by
    apply Int.cast_injective (α := ℂ); push_cast; field_simp at k3; linear_combination k3
  have isUnitComap : CoreCondition (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [k1Impl]; rintro (i | i) (j | j) <;> simp only [Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq] <;> (try split_ifs) <;> simp_all
  obtain ⟨κ, padicAlgCl_21, hκ⟩ := mk.val
  have n1 : ∀ c, σ (spanBound M τ c) = κ * spanBound M τ₁ c := fun c => by
    obtain ⟨n, hn⟩ := addIdentity_159 isUnitComap (spanBoundSubmodule c)
    rw [spanBoundIdentity_2, hκ M _ p2 dvd_rfl, hn, show ((2 * M ^ 2 : ℕ) : ℤ) = (2 * M : ℕ) * M by push_cast; ring, mul_smul,
      addEqAevalIdentity_3 _ _ _ M0, ← spanBoundIdentity_2, aevalIdentity_2, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ coreInProof_2,
      mulEqPow, one_mul]
  have z1Impl : spanBound M τ₁ c₀ ≠ 0 := right_ne_zero_of_mul (n1 c₀ ▸ (map_ne_zero σ).2 h0)
  have z2Impl : spanBound M τ' c₀ ≠ 0 := fun z => by simpa [matrixIdentity_3, h0, z] using hr c₀
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ₁ mk.tgt τ' hτ' ⟨_, div_ne_zero z2Impl z1Impl, funext fun c => by
    have := hr c
    rw [matrixIdentity_3, matrixIdentity_3, map_div₀, n1, n1, mul_div_mul_left _ _ padicAlgCl_21] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ z2Impl]⟩
  obtain ⟨ε, e1, e2⟩ := coreConditionEqArithmeticAction_2 l2Impl γ (B.idealIdentity_2 γ hγ)
  rw [← e2 _ mk.tgt] at z2Impl ⊢
  have prodEqMul := arithmeticActionGtMul_3 subgroupInProof_2 mk ε (.inl (coreCondition (NumberFieldValuationCondition.mul_left 2) e1))
  have d : 2 * M ∣ 2 * M ^ 2 := mul_dvd_mul_left 2 (dvd_pow_self M two_ne_zero)
  have c2 : CoreCondition (2 * M) (ε.1 * u (2 * M ^ 2)) 1 := mul_one (1 : matrixSymplecticGroup g ℤ) ▸ matrixIffMulAssoc e1 (coreCondition d isUnitComap)
  refine ⟨_, prodEqMul, coreCondition_3 (prodEqMul.zModIdentity _ _ p2 d) c2, ?_⟩
  obtain ⟨κ, padicAlgCl_21, hκ⟩ := prodEqMul.val
  obtain ⟨n, hn⟩ := addIdentity_159 c2 (spanBoundSubmodule c₀)
  obtain ⟨k, s, hk⟩ : ∃ (k : ℕ) (s : ℤ), k + aevalIdentity_2 n (spanBoundSubmodule c₀) = M * s := ⟨(-aevalIdentity_2 n (spanBoundSubmodule c₀) % M).toNat, -(-aevalIdentity_2 n (spanBoundSubmodule c₀) / M), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  refine ⟨8 * M * k, fun l N inlInr_2 hN a => ?_⟩
  rw [detNeAlgebraMap, detNeAlgebraMap, map_div₀, submoduleEqMul_2, submoduleEqMul_2, hκ _ N inlInr_2 (by convert hN using 1; ring), spanBoundIdentity_2 τ, hκ M _ p2 dvd_rfl, hn,
    addEqAevalIdentity_3 _ _ _ M0, ← spanBoundIdentity_2, mul_div_mul_left _ _ padicAlgCl_21, div_mul_eq_div_div_swap, div_eq_iff (valueNeZero _), mul_right_comm,
    powEqI, ← addEqMul, mulOneMulRightCancelEq (b := 0) s, oneIdentity, one_mul]
  have := congrArg (Int.cast : ℤ → ℂ) hk
  push_cast at this ⊢
  field_simp
  linear_combination this

theorem fromBlocksApply (m : SequenceOfBlowupsCondition.SubmoduleSymCondition) : AnalyticOnNhdSymCondition := fun g y => (m g y).1.1

end SiegelModularVarieties.InrInlCondition
