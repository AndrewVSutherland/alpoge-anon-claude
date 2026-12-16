import P.SiegelThetaBounds.ThetaCharacteristics.Subring
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec
import P.MixedShimuraVarieties.MixedSiegelBounds.MvPolynomialGt
import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial
import P.SiegelThetaBounds.ThetaNullValues.OrdLogHeight
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem existsEquivFinElim (g r M : ℕ) : ∃ (m : ℕ) (I : submoduleSubmoduleZMod g r M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : elimAddCases g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (elimAddCases g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 h6Impl h7 h8Impl i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem powBoundInProof_337 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
theorem addBound_191 {h A : ℝ} {a n w P : ℕ} (h0 : 0 ≤ h) (A2 : 2 ≤ A) (a1 : A ≤ a) (hP : 2 * a * (n * w) < P) :
    n * (w * (h + 1) / P) ≤ h / A / 2 + 1 := by
  have p1 : (2 * a * (n * w) : ℝ) < P := by exact_mod_cast hP
  have minAnalyticAt : (0 : ℝ) ≤ n * w := by positivity
  have p2 : 2 * A * (n * w) ≤ P := by nlinarith
  have P0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) p1
  have e : h / A / 2 + 1 = (h + 2 * A) / (2 * A) := by field_simp
  rw [e, ← mul_div_assoc, div_le_div_iff₀ P0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ h + 1), mul_nonneg P0.le (by linarith : 0 ≤ 2 * A - 1)]

section
variable {k : snocLast} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' H : ℝ} {x y : k} {w w' : ℕ}
theorem prodLeProdPowLePowLeftLe (h : submoduleInProof_3 k P t) (e : ∀ O, Q O → P O) (ht : t ≤ t') : submoduleInProof_3 k Q t' := fun S hS =>
  (h S fun v hvImpl => let ⟨O, a, b⟩ := hS v hvImpl; ⟨O, e O a, b⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem submoduleInProof_279 (ht : 0 ≤ t) (h : ∀ O, ¬ P O) : submoduleInProof_3 k P t := fun S hS => by
  rw [Finset.eq_empty_of_forall_notMem fun v hvImpl => let ⟨O, a, _⟩ := hS v hvImpl; h O a, Finset.sum_empty]; positivity
theorem valueNonneg_2 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
def CoeffWeightedHomogeneousComponent (H : ℝ) (x : k) (w : ℕ) : Prop := (Module.finrank ℚ k : ℝ) ≤ H ∧ Height.logHeight₁ x ≤ w * H
theorem CoeffWeightedHomogeneousComponent.mono (h : CoeffWeightedHomogeneousComponent H x w) (e : w ≤ w') : CoeffWeightedHomogeneousComponent H x w' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 e) ((Nat.cast_nonneg _).trans h.1))⟩
theorem CoeffWeightedHomogeneousComponent.aDistinct (h : CoeffWeightedHomogeneousComponent H x w) (e : Height.logHeight₁ y = 0) (w' : ℕ) : CoeffWeightedHomogeneousComponent H y w' :=
  ⟨h.1, e ▸ mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1)⟩
theorem CoeffWeightedHomogeneousComponent.mul (h : CoeffWeightedHomogeneousComponent H x w) (h' : CoeffWeightedHomogeneousComponent H y w') : CoeffWeightedHomogeneousComponent H (x * y) (w + w') :=
  ⟨h.1, (Height.logHeight₁_mul_le _ _).trans (by push_cast; linarith [h.2, h'.2])⟩
theorem CoeffWeightedHomogeneousComponent.fderivIdentity (h : CoeffWeightedHomogeneousComponent H x w) : CoeffWeightedHomogeneousComponent H x⁻¹ w := ⟨h.1, (Height.logHeight₁_inv x).trans_le h.2⟩
theorem CoeffWeightedHomogeneousComponent.evalLePow (h : CoeffWeightedHomogeneousComponent H x w) (h' : CoeffWeightedHomogeneousComponent H y w') : CoeffWeightedHomogeneousComponent H (x / y) (w + w') := div_eq_mul_inv x y ▸ h.mul h'.fderivIdentity
theorem CoeffWeightedHomogeneousComponent.pow (h : CoeffWeightedHomogeneousComponent H x w) (n : ℕ) : CoeffWeightedHomogeneousComponent H (x ^ n) (n * w) := ⟨h.1, by
  rw [Height.logHeight₁_pow, Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem CoeffWeightedHomogeneousComponent.intermediateFieldGt (h : CoeffWeightedHomogeneousComponent H x w) (h' : CoeffWeightedHomogeneousComponent H y w') : CoeffWeightedHomogeneousComponent H (x - y) (w + w' + 1) := ⟨h.1, by
  have a := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at a
  have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)) l2Impl
  push_cast; linarith [h.1, h.2, h'.2]⟩
theorem CoeffWeightedHomogeneousComponent.inlMemInr {ι : Type} (h : CoeffWeightedHomogeneousComponent H x w) (s : Finset ι) {f : ι → k} (hf : ∀ i, CoeffWeightedHomogeneousComponent H (f i) 1) : CoeffWeightedHomogeneousComponent H (∏ i ∈ s, f i) s.card :=
  ⟨h.1, by simpa using (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2)⟩
theorem addBound_150 {κ : Type} [Fintype κ] (y : κ → k) : ∃ H, (∀ i, CoeffWeightedHomogeneousComponent H (y i) 1) ∧
    ∀ (m w : ℕ) (ξ : Fin m → k), (∀ i, CoeffWeightedHomogeneousComponent H (ξ i) w) → ht ξ ≤ (m * w : ℕ) * (ht y + 1) := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have s : ∀ i, Height.logHeight₁ (y i) ≤ ∑ i, Height.logHeight₁ (y i) := fun i => Finset.single_le_sum
    (f := fun i => Height.logHeight₁ (y i)) (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)
  refine ⟨∑ i, Height.logHeight₁ (y i) + Module.finrank ℚ k, fun i => ⟨?_, ?_⟩, fun m w ξ h => ?_⟩
  · linarith [s i, Height.zero_le_logHeight₁ (y i)]
  · push_cast; linarith [s i]
  · rw [ht, ht, div_add_one d.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2).trans_eq ?_) d.le
    simp [mul_assoc]
theorem heightIdentity_5 (h0 : submoduleField) (σ : ℂ ≃+* ℂ) (e : σ x = y) : Height.logHeight₁ y = Height.logHeight₁ x := by
  have d : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have primrecGtUnpair_2 : ∀ x : k, sInfAlg ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun e => one_ne_zero (congrFun e 1),
      fun i => by fin_cases i <;> simp, by rw [← Height.logHeight₁_eq_logHeight, div_mul_cancel₀ _ d]⟩).1
  have := (h0.1 _ ![(x : ℂ), 1]).2.2.1 σ
  rw [show (fun i => σ (![(x : ℂ), 1] i)) = ![(y : ℂ), 1] from funext fun i => by fin_cases i <;> simp [e], primrecGtUnpair_2, primrecGtUnpair_2] at this
  exact (div_left_inj' d).1 this
omit [NumberField k] in
theorem statement_eq_proof_type {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) :
    (O.valuation.comap (algebraMap k ℂ)).IsEquiv (O'.valuation.comap (algebraMap k ℂ)) :=
  valuationComap _ _ fun a => by rw [← ValuationSubring.mem_comap, ← e, ValuationSubring.mem_comap]
omit [NumberField k] in
theorem valuationEqOne_49 {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ))
    (h : O.valuation (M : ℂ) = 1) : O'.valuation (M : ℂ) = 1 := by
  simpa using (statement_eq_proof_type e).eq_one_iff_eq_one (x := (M : k)).1 (by simpa using h)
theorem valuationIdentity_111 {O : ValuationSubring ℂ} {p : ℕ} (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) : ∃ π : k, π ≠ 0 ∧
    O.valuation (π : ℂ) < 1 ∧ (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ x : k, x ≠ 0 → ∃ b : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ b := by
  obtain ⟨π, hAlgebraMapNeZero_2, isUnitInProof_122, valuationBound, ord⟩ := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationIdentity_2 _ (Nat.cast_ne_zero.2 pp.ne_zero)
    ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.comapIffValuation_6 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ a : ℕ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := fun x h x0 => by
    obtain ⟨a, e⟩ := ord x h x0
    rw [← map_pow] at e
    have := le_antisymm ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.finrankLeDegree _ O _ _).1 e.le) ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.finrankLeDegree _ O _ _).1 e.ge)
    rw [map_pow, map_pow] at this
    exact ⟨a, this⟩
  refine ⟨π, hAlgebraMapNeZero_2, (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.comapIffValuation_6 _ O _).1 isUnitInProof_122, fun x h => (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.finrankLeDegree _ O x π).1
    (valuationBound _ ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.comapIffValuation_6 _ O _).2 h)), fun x x0 => ?_⟩
  rcases (O.comap (algebraMap k ℂ)).mem_or_inv_mem x with h | h
  · obtain ⟨a, e⟩ := key x h x0
    exact ⟨a, by rw [e, _root_.zpow_natCast]⟩
  · obtain ⟨a, e⟩ := key _ h (inv_ne_zero x0)
    refine ⟨-a, ?_⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← e, ← map_inv₀]; simp
end

theorem submoduleSpanInduction_2 : IsSymmSubCondition (subInProof_28 r) := fun S h => by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem arithmeticActionIdentity_48 (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) (𝔲 : Sub r) {T T₁ : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (e : T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) T) : arithmeticActionImpl γ.1 T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) (arithmeticActionImpl γ.1 T) :=
  ((traceDivisibility SubringSubtypeCondition l h ((l.extInProof_20 g r _ ((l.extInProof_10 g r).2.2.1 γ h).1).2.1 𝔲)).2.2 T hT).2.2.1 ▸ Set.mem_image_of_mem _ e
theorem lieIdentity_8 (l : submoduleFrame) {𝔲 : Sub r} (hu : IsSymmSubCondition 𝔲) {p T : Pt (g + r)} (hp : p ∈ detEqUniv g r) (h : T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p) :
    lieInProof_2 𝔲 T = lieInProof_2 𝔲 p := by
  have a := (((l.extInProof_3 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.extInProof_3 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le_sup_right p h)
  have b' := b.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  exact le_antisymm (sup_le (a'.subDepLeU l) le_sup_right) (sup_le (b'.subDepLeU l) le_sup_right)
theorem arithmeticActionLieIdentity (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {X X' : ℝ} {T T₁ : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (e : T₁ ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g (subInProof_28 r)) T) (h : ArtinLSeriesCarrier X T₁) (hX : X ≤ X') : ArtinLSeriesCarrier X' T := by
  obtain ⟨γ, N, h1, h2, h3⟩ := h
  refine ⟨γ, N, h1, h2.trans hX, ?_⟩
  have e' := arithmeticActionIdentity_48 SubringSubtypeCondition l h1 _ hT e
  have m := arithmeticActionMembership SubringSubtypeCondition l h1 hT
  generalize arithmeticActionImpl γ.1 T = p at e' m
  generalize arithmeticActionImpl γ.1 T₁ = p₁ at e' h3
  have e3Impl := lieIdentity_8 l submoduleSpanInduction_2 m e'
  rw [(((l.extInProof_3 g r).2.2 p m).2.2.2.2.2 _ submoduleSpanInduction_2).2.2.2] at e'
  obtain ⟨S, hS, rfl⟩ := e'
  have subIsSymm : S.IsSymm := by
    clear h3 e3Impl
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (submoduleSpanInduction_2 A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.extInProof_8 g r).1 p m
  obtain ⟨-, e1, e2, -⟩ := (l.extInProof_8 g r).2.1 (rankLeMinpoly p) m.2 (morGt p) _ (s.add subIsSymm)
  rw [← e S] at e1 e2
  unfold CutOutInWeightImpl at h3 ⊢
  rwa [e1, e2, e3Impl] at h3
theorem nLeLieTCondition (SubringSubtypeCondition : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (g r : ℕ) : ∃ N : ℕ, ∀ (𝔲 : Sub r) (γ : submoduleAddSubmonoid (g + r)) (X : ℝ), baseVarInProof γ → N ≤ X →
    ∀ T ∈ detEqUniv g r, LieTCondition 𝔲 X T (arithmeticActionImpl γ.1 T) := by
  obtain ⟨𝔭, p1, p2⟩ := (l.extInProof_3 g r).2.1
  obtain ⟨𝔥, hh⟩ := (l.lieCondition g r g r).2.2.2 𝔭 ⊥ 𝔭 (fun A => (p1 A).1) bot_le (fun A _ =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]; exact zero_mem _) le_rfl
  obtain ⟨N, hN⟩ := (l.conjInProof_2 (g + g) (r + r)).1 𝔥
  refine ⟨N, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.lieCondition g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [arithmeticActionEqEval] at d2
  obtain ⟨lieInProof_140, cjImpl⟩ := existsDerivation (g := g + g) (r := r + r) SubringSubtypeCondition δ 𝔥
  obtain ⟨s1, -, s3Impl⟩ := traceDivisibility SubringSubtypeCondition l d1 cjImpl
  have a0 : OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership T T) := (hh _).2 ⟨T, T, rfl, (p2 T hT).1, (p2 T hT).1, yMemSubmoduleSubmodule _ hT⟩
  obtain ⟨-, a1, a2, -⟩ := s3Impl _ a0.1
  refine ⟨lieInProof_140, N, hX, d2 T hT T hT ▸ a1 a0, s1 N hN, fun T₀ h₀ T'' _ h => ?_⟩
  obtain ⟨Y, y1Impl, y2⟩ := a2.ge ((a1 a0).submoduleSubmoduleIff.2 h)
  obtain ⟨S, S', rfl, b1Impl, b2Impl, b3Impl⟩ := (hh _).1 (a0.submoduleSubmoduleIff.1 y1Impl)
  rw [d2 S b1Impl.1 S' b2Impl.1] at y2
  have c := fun j => (submatrixEqCond j S (arithmeticActionImpl γ.1 S')).symm.trans ((congrArg (fun A => A.submatrix (ixImpl j) (ixImpl j)) y2).trans
    (submatrixEqCond j T₀ T''))
  obtain rfl : S = T₀ := c false
  obtain rfl : arithmeticActionImpl γ.1 S' = T'' := c true
  refine ((traceDivisibility SubringSubtypeCondition l hγ (derivationLie SubringSubtypeCondition l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨b2Impl.1, ?_⟩)
  rw [← sub_add_sub_cancel _ (grImpl S)]
  exact add_mem (integralBoundBound_2 bot_le b3Impl.2) (integralBoundBound_2 le_sup_right h₀.2)
theorem valuePos_100 (r : ℕ) : ∃ normedFieldEqNorm : Ox r → ℕ, normedFieldEqNorm none = 0 ∧ ∀ o, (normedFieldEqNorm o : ℚ) = inlIdentity o ⬝ᵥ inlIdentity o ∧ normedFieldEqNorm o ≤ r ∧ (o ≠ none → 0 < normedFieldEqNorm o) := by
  refine ⟨fun o => o.elim 0 fun p => (Finset.univ.filter fun j => j = p.1.1 ∨ j = p.1.2).card, rfl, ?_⟩
  rintro (_ | p)
  · simp [inlIdentity, dotProduct]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp), fun _ => Finset.card_pos.2 ⟨p.1.1, by simp⟩⟩
  simp only [Option.elim, inlIdentity, dotProduct, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
