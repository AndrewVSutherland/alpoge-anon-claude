import P.TranscendenceValuations.DualDerivationBases.ValueGroupFiniteIUnion
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformBoundedness.subIff
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal UltrafilterTendstoAtTopRepData Matrix
noncomputable section
variable {σ : UltrafilterTendstoAtTopRepData} {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q]

theorem adjoinMembership_25 (Φ : FamImpl ℚ Ω) {a : Ω} (ha : ¬ IsAlgebraic ℚ a) {L ι : Type} [Field L] [CharZero L] [Algebra Ω L] [Finite ι]
    (z : ι → L) (alg : Algebra.IsAlgebraic (adjoin Ω (Set.range z)) L) :
    ∃ (n : ℕ) (D : Fin (n + 1) → Derivation ℚ L L) (y : Fin (n + 1) → L), DerivationIsTranscendenceBasisDual ℚ D y ∧ ∀ i, y i ∈ adjoin Ω (Set.range z) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = Set.range (algebraMap Ω L ∘ Φ.b) ∪ Set.range z := ⟨_, rfl⟩
  have s1 : ∀ a ∈ S, a ∈ (adjoin ℚ S).toSubfield := fun a h => subset_adjoin ℚ S h
  have s2 : ∀ c, c ∈ (adjoin ℚ S).toSubfield.comap (algebraMap Ω L) := fun c => valuationLeH (Ω := ℚ) (s := Set.range Φ.b) _
    (fun q => SubfieldClass.ratCast_mem _ q) (Set.forall_mem_range.2 fun i => s1 _ (hS.ge (Or.inl ⟨i, rfl⟩))) (Φ.top.ge mem_top)
  have le : (adjoin Ω (Set.range z)).toSubfield ≤ (adjoin ℚ S).toSubfield := fun c hc =>
    valuationLeH (Ω := Ω) (s := Set.range z) (adjoin ℚ S).toSubfield s2 (fun c h => s1 _ (hS.ge (Or.inr h))) hc
  obtain ⟨n, y, tb, hy⟩ := isTranscendenceBasisMemS_2 (K := ℚ) (s := S) (((Set.finite_range _).union (Set.finite_range z)).subset hS.le)
    ⟨fun c => (alg.isAlgebraic c).ringHom_of_comp_eq (S := adjoin ℚ S)
      (Subfield.inclusion le) (RingHom.id L) (RingHom.injective _) rfl⟩
  cases n with
  | zero =>
    exact (ha ((isAlgebraic_algHom_iff (algebraMap Ω L).toRatAlgHom (algebraMap Ω L).injective).1
      ((tb.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic _))).elim
  | succ n =>
    choose D hD using fun a => existsDerivation_3 tb fun b => if a = b then 1 else 0
    refine ⟨n, D, y, ⟨tb, hD⟩, fun i => ?_⟩
    obtain ⟨j, h⟩ | h := hS.le (hy i)
    · rw [← h]; exact IntermediateField.algebraMap_mem _ (Φ.b j)
    · exact subset_adjoin _ _ h

abbrev wt (Φ : FamImpl ℚ Ω) {L : Type} [Field L] [Algebra Ω L] {l m : ℕ} (b : Fin l → Ω) (c w ν : ℕ) (z : Fin m → Fin (Φ.M + 1) → L)
    (O : ValuationSubring L) : O.ValueGroup :=
  max 1 (valueGroupInProof O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, valueGroupInProof O ((eNNRealIdentity Φ.F)^[ν] (z i)) ^ w
theorem aevalLeValuation (loc : IsCompactSpanBoundCondition) (Φ : FamImpl ℚ Ω) {L τ : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Ω L] [Fintype τ] {l m n : ℕ}
    (b : Fin l → Ω) (c w ν : ℕ) {z : Fin m → Fin (Φ.M + 1) → L} {D : Fin (n + 1) → Derivation ℚ L L} {y : Fin (n + 1) → L}
    (isTranscendenceBasisEqTrdeg : DerivationIsTranscendenceBasisDual ℚ D y) (E : IntermediateField Ω L) (hy : ∀ i, y i ∈ E) (hEMembership_4 : ∀ i j, z i j ∈ E) (zeroMembership_2 : ∀ i, Φ.I ≤ colLeSpan Ω (z i))
    (z0 : ∀ i ν, (eNNRealIdentity Φ.F)^[ν] (z i) ≠ 0) (g : τ → L) (inlInProof_2 : ∀ J, g J ∈ E) (hg : ∀ J, CoeffEvalCondition D (g J) (Φ.δ ^ ν) (wt Φ b c w ν z)) :
    ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, aevalInProof_3 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) →
      ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧ valueGroupInProof O g ^ Φ.δ ^ ν ≤ O.valuation (aevalInProof_3 D u) ^ Φ.δ ^ ν *
        (wt Φ b c w ν z O * max 1 (valueGroupInProof O (algebraMap Ω L ∘ Fin.append Φ.b b)) ^ Φ.δ ^ ν) := by
  obtain ⟨l₁, s, s0, toNNRealInProof, hs⟩ : CountGeneralPositionCondition E (wt Φ b c w ν z) :=
    ((CountGeneralPositionCondition.opt (a := algebraMap Ω L ∘ b) fun i => E.algebraMap_mem (b i)).pow (c * Φ.δ ^ ν)).mul
      (CountGeneralPositionCondition.inlMemInr (fun i => (CountGeneralPositionCondition.subringLinearMap (z0 i ν) (powMemP E Φ.F ν (hEMembership_4 i))).pow w) Finset.univ)
  obtain ⟨l₂, s', -, hToNNRealIdentity_2, hs'⟩ := CountGeneralPositionCondition.inlMemInr (fun i => (CountGeneralPositionCondition.subringLinearMap (a := z i) (z0 i 0) (hEMembership_4 i)).pow w) Finset.univ
  obtain ⟨U, hU, hO⟩ := loc ℚ L n D y isTranscendenceBasisEqTrdeg (E.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q) (Φ.δ ^ ν) _ _ _ _
    (g ∘ (Fintype.equivFin τ).symm) s s' (algebraMap Ω L ∘ Fin.append Φ.b b) hy (fun i => inlInProof_2 ((Fintype.equivFin τ).symm i)) toNNRealInProof hToNNRealIdentity_2
    (fun i => E.algebraMap_mem (Fin.append Φ.b b i)) (pow_pos (two_pos.trans_le Φ.two) ν) s0
    (fun i O u h => (hg ((Fintype.equivFin τ).symm i) O u h).trans_eq (congrArg _ (hs O).symm)) fun O h1 h2 => by
      have h3 : valueGroupInProof O (algebraMap Ω L ∘ b) ≤ 1 :=
        Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (by simpa using h2 (Fin.natAdd _ i))
      simp only [hs, hs', wt]
      rw [max_eq_left h3, one_pow, one_mul, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => by
        rw [valueGroupIdentity_6 Φ O (fun q => by simpa using h1 q) (fun i => by simpa using h2 (Fin.castAdd _ i)) ν _ (zeroMembership_2 i),
          pow_right_comm]
  exact ⟨U, hU, fun O h => by simpa only [hs, valueGroupIdentity] using hO O h⟩
theorem push (Φ : FamImpl ℚ Ω) {L Q τ : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] [Fintype τ] {l l' m : ℕ}
    (e : L →ₐ[Ω] Q) (b : Fin l → Ω) (b' : Fin l' → Ω) (c w ν A : ℕ) (z : Fin m → Fin (Φ.M + 1) → L) (η j : L) (v : τ → L)
    (O : ValuationSubring Q) {O' : ValuationSubring L} (hO : O' = O.comap e.toRingHom)
    (h : valueGroupInProof O' (η • v) ^ A ≤ O'.valuation j ^ A * (wt Φ b c w ν z O' * max 1 (valueGroupInProof O' (algebraMap Ω L ∘ b')) ^ A)) :
    (∀ u, O'.valuation u = 1 → O.valuation (e u) = 1) ∧ O.valuation (e η ^ A) * valueGroupInProof O (e ∘ v) ^ A ≤ O.valuation (e j) ^ A *
      (wt Φ b c w ν (fun i => e ∘ z i) O * max 1 (valueGroupInProof O (algebraMap Ω Q ∘ b')) ^ A) := by
  subst hO
  obtain ⟨φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := monotoneEqValuation e.toRingHom O
  have evalIdentity : ∀ {ι : Type} (b : ι → Ω), e.toRingHom ∘ algebraMap Ω L ∘ b = algebraMap Ω Q ∘ b := fun b =>
    _root_.funext fun i => e.commutes _
  refine ⟨fun u hu => (mvPolynomialInProof_1022 u).symm.trans (by rw [hu, map_one]), ?_⟩
  replace h := mvPolynomialAeval_74 h
  rw [valuationIdentity_49] at h
  simp only [wt, map_pow, map_mul, map_prod, mvPolynomialAeval_74.map_max, map_one, mvPolynomialInProof_1022, valueGroupIdentity_5 mvPolynomialAeval_74 mvPolynomialInProof_1022, evalIdentity] at h
  rw [map_pow, ← mul_pow]
  simp only [wt, ← powIdentity_366]
  exact h
theorem trueGt {B κ τ : Type} [Fintype B] [Fintype κ] [Fintype τ] {j : B → σ.Q} {u : B → κ → σ.Q} (fb : σ.RepMonoCondition j u 0)
    (v : τ → σ.Q) {g : σ.Q} (g0Impl : g ≠ 0) (A : ℕ) {f c} (hb : DynamicalSmallPoints.ContainsSpecialLinearImpl.AffineHeightSubfieldCondition σ f c) (key : ∀ O : ValuationSubring σ.Q, Over AlgebraicClosureCarrier O →
      ∃ β, (∀ i, O.valuation (u β i) = 1) ∧ O.valuation g * valueGroupInProof O v ^ A ≤ O.valuation (j β) ^ A * f O) : A * σ.gam v ≤ c := by
  rcases eq_or_ne v 0 with rfl | v0
  · exact ((congrArg _ (σ.gamEqZero 0)).trans (mul_zero _)).trans_le zero_le
  obtain ⟨_, _, v', v1, v2, -⟩ := σ.affineHeightDistinct v A
  obtain ⟨_, _, t, -, t1, t2⟩ := hb
  simp only [← v1, ← t1] at key
  have m1 := σ.gamBound_2 t (v2 v0) fb A 0 1 g0Impl ∅ ∅ (fun O h => (key O h).imp fun _ h => by rw [pow_one]; exact h.2)
    (fun q _ => (key _ (σ.overValuationSubring q)).imp fun _ h => ⟨h.1, by rw [pow_one]; exact h.2⟩) fun _ h => h.elim
  have prodEqMul := σ.multiplicativeIff v v' v0 A 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, v1]
  simp only [σ.matrixEqZero_67, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 prodEqMul
  exact prodEqMul.trans (m1.trans t2)
theorem instConjActToConjAct {A m c w W : ℕ} {x β₁ β₂ H : ℝ≥0∞} (A0Impl : 0 < A) (h1 : m ≤ A) (h2 : w ≤ W)
    (h : A * x ≤ (c * A : ℕ) * β₁ + m * (w * H) + A * β₂) : x ≤ c * β₁ + W * H + β₂ := by
  refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 A0Impl.ne') (natCast_ne_top _)).1 (h.trans ?_)
  rw [mul_add, mul_add, Nat.cast_mul, mul_comm (c : ℝ≥0∞) A, mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 h1) (mul_le_mul' (Nat.cast_le.2 h2) le_rfl))) le_rfl
omit [CharZero Ω] in
theorem algebraMapIdentity_370 {L Q : Type} [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] (e : L →ₐ[Ω] Q) {M m r : ℕ} (P : Fin r → subringInProof_4 M Ω)
    (C : Matrix (Fin m → Fin r) (Fin m → Fin r) Ω) (z : Fin m → Fin (M + 1) → L) (T : Subfield Q)
    (h1 : ∀ a, algebraMap Ω Q a ∈ T) (h2 : ∀ i j, e (z i j) ∈ T) :
    (C.map (algebraMap Ω Q) *ᵥ evalEqSum P fun i => e ∘ z i) = e ∘ (C.map (algebraMap Ω L) *ᵥ evalEqSum P z) ∧
      (∀ J, (C.map (algebraMap Ω L) *ᵥ evalEqSum P z) J ∈ adjoin Ω (Set.range z.uncurry)) ∧
      ∀ a ∈ adjoin Ω (Set.range z.uncurry), e a ∈ T := by
  refine ⟨_root_.funext fun J => ?_, fun J => sum_mem fun K _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (prod_mem fun i _ => aevalMemAdjoin _ (z := z i) (fun j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) _), fun a h => valuationLeH (T.comap e.toRingHom)
      (fun c => by simpa using h1 c) (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact h2 i j) h⟩
  simp only [Function.comp_apply, mulVec, dotProduct, evalEqSum, map_sum, map_mul, map_prod, aevalIdentity_98, Matrix.map_apply,
    AlgHom.commutes]
theorem existsIsAlgebraic_3 (Φ : FamImpl ℚ Ω) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.gam (algebraMap Ω σ.Q ∘ y₀) ≠ 0) :
    ∃ a : Ω, ¬ IsAlgebraic ℚ a := not_forall.1 fun h => h₀ (gamEqZero_11 fun p =>
  (IntermediateField.mem_bot.1 (Φ.reg (y₀ p) (h _))).imp fun q e =>
    (congrArg (algebraMap Ω σ.Q) e).symm.trans (map_ratCast (algebraMap Ω σ.Q) q))

theorem sMemEval (stepSub : submoduleInProof_109) (loc : IsCompactSpanBoundCondition) (finInProof_2 : CharZeroFamCondition_3) (Φ : FamImpl ℚ Ω) (T : Subfield σ.Q) (hT : ∀ a ∈ T, SubmoduleMatrixCondition a ∧ σ.gam ![1, a] ≠ ⊤)
    (mvPowerSeriesPderiv : ∀ a, algebraMap Ω σ.Q a ∈ T) {ι : Type} [Fintype ι] (y₀ : ι → Ω) (h₀ : σ.gam (algebraMap Ω σ.Q ∘ y₀) ≠ 0)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) :
    ∃ (A : InrInlCondition_2 Φ.I) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
      C.det ≠ 0 ∧ ∀ x : Fin m → Fin (Φ.M + 1) → σ.Q, (∀ i j, x i j ∈ T) →
        (∀ i ν, (eNNRealIdentity Φ.F)^[ν] (x i) ≠ 0 ∧ σ.gam ((eNNRealIdentity Φ.F)^[ν] (x i)) ≤ H) → AlgebraicIndependentIntermediate Φ.I Φ.κ x → σ.gam (C *ᵥ evalEqSum (A.P a) x) ≤ C₀ := by
  obtain ⟨A, l, c, b, w, hA⟩ := finInProof_2 Ω Φ
  obtain ⟨a₀, h₀⟩ := existsIsAlgebraic_3 Φ y₀ h₀
  have k : ∀ {l : ℕ} (b : Fin l → Ω), ∃ β ≠ ⊤, DynamicalSmallPoints.ContainsSpecialLinearImpl.AffineHeightSubfieldCondition σ (fun O => max 1 (valueGroupInProof O (algebraMap Ω σ.Q ∘ b))) β := fun b =>
    ⟨_, σ.gamNeTop (algebraMap Ω σ.Q ∘ b) fun j => (hT _ (mvPowerSeriesPderiv (b j))).2, containsSpecialLinearGtMax _⟩
  obtain ⟨β₁, f1, k1Impl⟩ := k b
  obtain ⟨β₂, f2, k2Impl⟩ := k (Fin.append Φ.b b)
  refine ⟨A, c * β₁ + (∑ a, w a : ℕ) * H + β₂, add_ne_top.2 ⟨add_ne_top.2 ⟨mul_ne_top (natCast_ne_top _) f1,
    mul_ne_top (natCast_ne_top _) hH⟩, f2⟩, fun a m => ?_⟩
  obtain ⟨C, hC, hN⟩ := hA a m m
  clear hA
  refine ⟨C.map (algebraMap Ω σ.Q), by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero], fun x hx hg hi => ?_⟩
  have k3 : ∀ i, DynamicalSmallPoints.ContainsSpecialLinearImpl.AffineHeightSubfieldCondition σ (valueGroupInProof · ((eNNRealIdentity Φ.F)^[m] (x i))) H := fun i =>
    ⟨_, inferInstance, _, (hg i m).1, fun _ => rfl, (hg i m).2⟩
  have k4 := ((k1Impl.pow (c * Φ.δ ^ m)).mul (DynamicalSmallPoints.ContainsSpecialLinearImpl.AffineHeightSubfieldCondition.inlMemInr fun i => (k3 i).pow (w a))).mul (k2Impl.pow (Φ.δ ^ m))
  obtain ⟨L, _, _, _, e, z', hz, alg⟩ := isAlgebraicIdentity (K := Ω) x.uncurry
  obtain ⟨z, rfl⟩ : ∃ z : Fin m → Fin (Φ.M + 1) → L, z' = z.uncurry := ⟨Function.curry z', rfl⟩
  obtain rfl : x = fun i => e ∘ z i := funext₂ fun i j => (hz (i, j)).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  obtain ⟨n, D, y, isTranscendenceBasisEqTrdeg, hy⟩ := adjoinMembership_25 Φ h₀ _ alg
  replace hi := algebraicIndependentGt e hi
  obtain ⟨η, hOneBound_26, hValuePos_3, hη⟩ := hN L n D y z isTranscendenceBasisEqTrdeg hi hy
  clear hN
  obtain ⟨ev, submoduleZMod_6, eT⟩ := algebraMapIdentity_370 e (A.P a) C z T mvPowerSeriesPderiv hx
  rw [ev]
  generalize C.map (algebraMap Ω L) *ᵥ evalEqSum (A.P a) z = v at hη submoduleZMod_6
  obtain ⟨U, hU, hO⟩ := aevalLeValuation loc Φ b c (w a) m (z := z) isTranscendenceBasisEqTrdeg _ hy
    (fun i j => subset_adjoin Ω (Set.range z.uncurry) ⟨(i, j), rfl⟩) (fun i => (hi.1 i).1)
    (fun i ν h => (hg i ν).1 ((powIdentity_366 e Φ.F ν (z i)).symm.trans (by rw [h]; exact _root_.funext fun _ => map_zero e)))
    (η • v) (fun J => mul_mem hOneBound_26 (submoduleZMod_6 J)) hη
  have fb := stepSub σ T hT L e.toRingHom _ D y U isTranscendenceBasisEqTrdeg (fun i => eT _ (hy i)) fun u hu => ⟨(hU u hu).1, fun i => eT _ ((hU u hu).2 i)⟩
  refine instConjActToConjAct (pow_pos (two_pos.trans_le Φ.two) m) ((Fintype.card_fin m).trans_le (Nat.lt_pow_self Φ.two).le)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    (trueGt fb _ (pow_ne_zero (Φ.δ ^ m) ((map_ne_zero e).2 hValuePos_3)) _ k4 fun O h => ?_)
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := hO (O.comap e.toRingHom) fun q =>
    ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact algebraMapMembership_2 h q)
  obtain ⟨p1, p2⟩ := push Φ e b _ c (w a) m _ z η _ v O rfl wittVector
  exact ⟨⟨u, u1⟩, fun i => p1 _ (primrecGtUnpair i), p2⟩

section
variable {k Q ι : Type} [Field k] [Field Q] [Algebra k Q] {M : ℕ}
theorem algebraMapIdentity_4 [IsAlgClosed Q] (E : IntermediateField k Q) {I : Ideal (subringInProof_4 M Q)} {F : Fin (M + 1) → subringInProof_4 M Q} (differentiableOnGtEval : logDet E I F)
    (pr : I.IsPrime) (hom : Hom I) {δ t : ℕ} (isHomogeneousInProof : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ I, bind₁ F P ∈ I)
    (G : Fin (M + 1) → Fin (M + 1) → subringInProof_4 M Q) (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧
      ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E) {J : Ideal (subringInProof_4 M E)}
    (hJImpl : J = I.comap (MvPolynomial.map (algebraMap E Q))) : ∃ (F' : Fin (M + 1) → subringInProof_4 M E) (G' : Fin (M + 1) → Fin (M + 1) → subringInProof_4 M E),
      Hom J ∧ (∀ (L : Type) [Field L] [Algebra E L], (J.map (MvPolynomial.map (algebraMap E L))).IsPrime) ∧
      Algebra.trdeg E (subringInProof_4 M E ⧸ J) = Algebra.trdeg Q (subringInProof_4 M Q ⧸ I) ∧ (∀ j, (F' j).IsHomogeneous δ) ∧ (∀ P ∈ J, bind₁ F' P ∈ J) ∧
      eNNRealIdentity (L := Q) F' = eNNRealIdentity F ∧ (∀ i j, (G' i j).IsHomogeneous t) ∧ ∀ i, X i ^ (t + δ) - ∑ j, G' i j * F' j ∈ J := by
  choose F' hF using fun j => exists_liftImpl (K := E) (F j) fun α => ⟨⟨_, differentiableOnGtEval.1 j α⟩, rfl⟩
  choose G' hG' using fun i j => exists_liftImpl (K := E) (G i j) fun α => ⟨⟨_, ((hG i).2 j).2 α⟩, rfl⟩
  have hh : ∀ {P : subringInProof_4 M E} {P' m}, MvPolynomial.map (algebraMap E Q) P = P' → P'.IsHomogeneous m → P.IsHomogeneous m :=
    fun e h => IsHomogeneous.of_map (algebraMap E Q).injective (by rw [e]; exact h)
  have d2 : J.map (MvPolynomial.map (algebraMap E Q)) = I := by rw [hJImpl]; exact differentiableOnGtEval.2
  have prodApply : ∀ P, P ∈ J ↔ MvPolynomial.map (algebraMap E Q) P ∈ I := fun P => by rw [hJImpl, Ideal.mem_comap]
  have p2 : (J.map (MvPolynomial.map (algebraMap E Q))).IsPrime := by rw [d2]; exact pr
  refine ⟨F', G', fun P hP m => ?_, fun L _ _ => aMemIntermediateField J p2, (trdegIdentity_3 J p2).trans (by rw [d2]), fun j => hh (hF j) (isHomogeneousInProof j),
    fun P hP => ?_, funext₂ fun x j => ?_, fun i j => hh (hG' i j) ((hG i).2 j).1, fun i => ?_⟩
  · have e : MvPolynomial.map (algebraMap E Q) (homogeneousComponent m P) =
        homogeneousComponent m (MvPolynomial.map (algebraMap E Q) P) := MvPolynomial.ext _ _ fun α => by
      simp only [coeff_map, coeff_homogeneousComponent]; split_ifs <;> simp
    rw [prodApply, e]; exact hom _ ((prodApply P).1 hP) m
  · rw [prodApply, map_bind₁, _root_.funext hF]; exact maps _ ((prodApply P).1 hP)
  · change aeval x (F' j) = aeval x (F j)
    rw [← hF, aeval_map_algebraMap]
  · simpa only [prodApply, map_sub, map_pow, map_X, map_sum, map_mul, hF, hG'] using (hG i).1
theorem rangeEqTop [Algebra ℚ Q] (y : ι → Q) (T : Subfield Q) (h : ∀ i, y i ∈ T) : ∃ y' : ι → adjoin ℚ (Set.range y),
    algebraMap _ Q ∘ y' = y ∧ (∀ a, a ∈ Subfield.closure (Set.range y')) ∧ ∀ a : adjoin ℚ (Set.range y), algebraMap _ Q a ∈ T := by
  let y' : ι → adjoin ℚ (Set.range y) := fun p => ⟨y p, subset_adjoin _ _ ⟨p, rfl⟩⟩
  refine ⟨y', rfl, fun a => ?_, fun a => valuationLeH T (fun q => by simp) (Set.forall_mem_range.2 h) a.2⟩
  obtain ⟨a', h1, h2⟩ := valuationLeH (Ω := ℚ) (s := Set.range y) (a := a.1) ((Subfield.closure (Set.range y')).map (algebraMap _ Q))
    (fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q)
    (by rintro _ ⟨p, rfl⟩; exact ⟨y' p, Subfield.subset_closure ⟨p, rfl⟩, rfl⟩) a.2
  rwa [← show a' = a from Subtype.ext h2]
end
theorem existsSubmoduleAnalyticAt (D : CardSubMembershipCondition σ) (hom : ∀ j, (D.F j).IsHomogeneous D.δ) {H : ℝ≥0∞}
    (hb : ∀ x : Fin (D.M + 1) → σ.Q, x ∈ D.P → σ.gam x ≤ H) (ν : ℕ) {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) :
    (eNNRealIdentity D.F)^[ν] x ≠ 0 ∧ σ.gam ((eNNRealIdentity D.F)^[ν] x) ≤ H := by
  obtain ⟨c, hc⟩ : ∃ c : σ.Q, c • (eNNRealIdentity D.F)^[ν] x ∈ D.P := by
    induction ν with
    | zero => exact ⟨1, by rw [one_smul]; exact hx⟩
    | succ ν ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', h⟩ := D.adjoinLeSubmodule _ hc
      rw [powIdentity_11 hom, smul_smul, ← Function.iterate_succ_apply' (eNNRealIdentity D.F)] at h
      exact ⟨_, h⟩
  exact ⟨right_ne_zero_of_smul hc.1, (σ.gamEqTor _ (left_ne_zero_of_smul hc.1)).ge.trans (hb _ hc)⟩

theorem genLow : submoduleMatrixBinaryPolynomial := by
  intro subgroupInProof_5 hb stepSub loc finInProof_2 σ D
  obtain ⟨T, hT⟩ := existsSubmoduleAlgebraMap σ
  obtain ⟨H, hH, hb⟩ := hb σ D
  obtain ⟨-, hom, cert⟩ := subgroupInProof_5 σ D.tosubmoduleInProof_22
  obtain ⟨t, G, hG⟩ := cert _ D.differentiableOnGtEval
  obtain ⟨F, G', d1, d2, d3, mulLePow, valuationIdentity_8, ap, valueEqZero_18, hPrimrecGtZip⟩ := algebraMapIdentity_4 D.E D.differentiableOnGtEval D.prime D.hom hom D.maps G hG (J := D.J) rfl
  have sqrtInProof_3 : ∀ x ∈ D.P, ∀ i, x i = 1 → ∀ j, x j ∈ T := fun x hx i hi j =>
    (hT _).2 ⟨hx.2.2.1 j, ne_top_of_le_ne_top hH ((gamBound_5 hi j).trans (hb x hx))⟩
  obtain ⟨y, y1Impl, y2, ElimInrBindCondition⟩ := rangeEqTop D.y.uncurry T fun p => sqrtInProof_3 _ (D.mem p.1).1 0 (D.mem p.1).2 p.2
  obtain ⟨s, b, top, mNePolynomial⟩ := valueGroupIdentity_2 (two_pos.trans_le D.two).ne' D.J F G' mulLePow valueEqZero_18 hPrimrecGtZip y y2
  obtain ⟨A, C₀, h0, h⟩ := sMemEval stepSub loc finInProof_2
    { s := s, M := D.M, κ := D.κ, δ := D.δ, b := b, top := top, reg := fun a => idealMemAdjoin a ((hT _).1 (ElimInrBindCondition a)).1, two := D.two
      pos := D.pos, I := D.J, hom := d1, aMemIntermediateField := d2, dim := d3.trans D.dim, F := F, isHomogeneousInProof := mulLePow, maps := valuationIdentity_8
      mNePolynomial := fun L _ _ O x _ => mNePolynomial L O x } T (fun a => (hT a).1) ElimInrBindCondition y (by rw [y1Impl, D.one]; exact one_ne_zero) hH
  refine ⟨A, C₀, h0, fun a m => ?_⟩
  obtain ⟨C, h1, h2⟩ := h a m
  refine ⟨C, h1, fun x hx hi => h2 x (fun i => (hi.1 i).2.elim (sqrtInProof_3 _ (hx i))) (fun i ν => ?_) hi⟩
  dsimp only
  rw [ap]
  exact existsSubmoduleAnalyticAt D.toCardSubMembershipCondition hom hb ν (hx i)

end
end UniformBoundedness.subIff
