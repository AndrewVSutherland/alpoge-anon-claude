import P.MixedShimuraVarieties.MixedLieSubalgebras.AddIffSubmoduleSubmodule
import P.MixedShimuraVarieties.MixedLieSubalgebras.AevalNeEval
import P.MixedShimuraVarieties.MixedLieSubalgebras.ExistsMvPolynomialIdeal
import P.MixedShimuraVarieties.MixedLieSubalgebras.SubmatrixLeTrace

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem tEqSubmatrix {g₁ r₁ : ℕ} {T : Pt (g₁ + g + (r₁ + r))} (h : T.IsSymm)
    (o : ∀ i j, T (elimBoxEq g₁ r₁ g r (.inl i)) (elimBoxEq g₁ r₁ g r (.inr j)) = 0) : T = boundedDegreeMembership (T.submatrix
      (elimBoxEq g₁ r₁ g r ∘ .inl) (elimBoxEq g₁ r₁ g r ∘ .inl)) (T.submatrix (elimBoxEq g₁ r₁ g r ∘ .inr) (elimBoxEq g₁ r₁ g r ∘ .inr)) := by
  have o' := fun i j => (h.apply _ _).trans (o i j)
  ext i j
  obtain ⟨i | i, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective j <;>
    simp [o, o', boundedDegreeMembership]
theorem mvPolynomialEvalGt {g₁ r₁ : ℕ} {κ : Type} {d : ℂ → κ → ℂ} {U : ℂ → Pt (g + r)} {Δ : Pt (g + r)} (h : factorialContainsSpecialLinear d U Δ)
    (s : Pt (g₁ + r₁)) : factorialContainsSpecialLinear d (fun t => boundedDegreeMembership s (U t)) (boundedDegreeMembership 0 Δ) := fun P hP => by
  choose q hq using fun x => show ∃ q : MvPolynomial (κ ⊕ AlgebraicNumbersCondition (g + r)) ℂ, ∀ t T, eval (Sum.elim (d t) (padicIntIffValuation T)) q =
      Sum.elim (d t) (padicIntIffValuation (boundedDegreeMembership s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [boundedDegreeMembership, padicIntIffValuation]⟩, ⟨0, by simp [boundedDegreeMembership, padicIntIffValuation]⟩, ⟨0, by simp [boundedDegreeMembership, padicIntIffValuation]⟩,
      ⟨X (.inr (i, j)), by simp [boundedDegreeMembership, padicIntIffValuation]⟩]
  simpa only [evalIdentity_8, hq, addIdentity_279] using h (bind₁ q P) fun t ht => by simpa only [evalIdentity_8, hq] using hP t ht
theorem submoduleBound_36 {n : ℕ} (𝔥 : Lie n) (T : Pt n) :
    Submodule.span ℂ ((fun A : matrixSymplecticGroup n ℂ => matrixInProof_36 T * A * matrixInProof_37 T) '' integralBound 𝔥) ≤ evalEqCoeff 𝔥 T := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun A hA => ?_)
  induction hA using Submodule.span_induction with
  | mem x hx => exact hx.elim fun A h => Submodule.subset_span ⟨A, h.1, h.2 ▸ rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  | smul t x _ hx => simpa using Submodule.smul_mem _ t hx
theorem tMemInter (b : MvPolynomialSubringCondition_2) {M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c₀ 𝒯) {𝔲 : Sub r} {D : distLeAdd g r M 𝔲}
    {V : Set (Pt (g + r))} (hV : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V) {Z : mvPowerSeries_2 g r M 𝔲} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r)
    (h : ∀ P k, P.IsHomogeneous k → (∀ T ∈ V ∩ Z.Z, eval (co M T) P = 0) → eval (co M T) P = 0) : T ∈ V ∩ Z.Z := by
  obtain ⟨𝓕, u1, primrecGtUnpair⟩ := ((((b.conjInProof_4 g r M _ _ hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).1
  refine ⟨primrecGtUnpair.ge ⟨hT, fun f hf => ?_⟩, hT, funext fun i => ?_⟩
  · obtain ⟨n, P, wittVector, -, rfl⟩ := u1 hf
    exact h P n wittVector fun T hT => (primrecGtUnpair.le hT.1).2 _ hf
  · have := h _ _ ((isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)) fun T hT => by
      rw [map_sub, ← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25, hT.2.2, sub_self]
    rwa [map_sub, ← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25, sub_eq_zero] at this

theorem ballMembership_8 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) {M : ℕ} (M0 : 0 < M) {c₀ : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hg : ValuationCondition g M c₀ 𝒯) {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} (ha : D.AlgImpl) {V : Set (Pt (g + r))}
    (hV : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V) (Z : mvPowerSeries_2 g r M 𝔲) (g₁ r₁ : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (μ μ' : ℕ) :
    ∃ C : ℝ, ∀ s : Pt (g₁ + r₁), MorGtSubmoduleCondition c s → ∀ (k N : ℕ) (S : Finset (Pt (g + r))), 1 ≤ N →
      (∀ p ∈ S, MorGtSubmoduleCondition c p ∧ p ∈ V ∩ Z.Z ∧ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p) = k ∧ ∃ 𝔥, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s p) ∧ TotalDegreeCondition 𝔥 N ∧ bMemV (integralBound 𝔥) (boundedDegreeMembership s p) = μ ∧
        rNeDistBound (integralBound 𝔥) (boundedDegreeMembership s p) = μ' ∧ ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T) → T ∈ D.aevalIdentity_2 p) → C * (N : ℝ) ^ ε < S.card →
      ∃ T : ℂ → Pt (g + r), T 0 ∈ S ∧ MetricBallCondition_3 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
        ∀ 𝔩, SubSubmoduleCondition 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ submoduleSubmodule 𝔩 (T 0)) → MvPolynomialMetricCondition (1 + minpolyIdentity (𝔩 ⊓ lieInProof_2 𝔲 (T 0)) (T 0)) (existsNeZeroInjective T) := by
  classical
  obtain ⟨M', δ, β, _, m0, hf⟩ := aevalNeEval b M0 (b.extInProof_2 g r M _ _ hg) (W := V ∩ Z.Z) (fun _ h => h.2.1) g₁ r₁
  obtain ⟨L, _, R, hR⟩ := valuationLePow_3 k (g₁ + g + (r₁ + r)) μ μ' (idealMvPowerSeries_2 (g₁ + g + (r₁ + r)) × idealMvPowerSeries_2 (g₁ + g + (r₁ + r)))
  obtain ⟨δ', hδ⟩ := Finite.exists_le fun i => (R i).totalDegree
  obtain ⟨e, ms⟩ := l.conjInProof_46 (g₁ + g) (r₁ + r) c hc
  obtain ⟨rk, C₁, finrankEqProd⟩ := (l.conjInProof_24 (g₁ + g) (r₁ + r)).imp_right (· c hc)
  obtain ⟨C, addBound_2⟩ := b.conjInProof_55 (g₁ + g) (r₁ + r) M' (δ + δ' + 1) c (ε / (e + 1 : ℕ)) ((idealMvPowerSeries_2 (g₁ + g + (r₁ + r)) ×
    idealMvPowerSeries_2 (g₁ + g + (r₁ + r))) × idealMvPowerSeries_2 (g₁ + g + (r₁ + r)) × idealMvPowerSeries_2 (g₁ + g + (r₁ + r))) (L ⊕ Fin (g₁ + r₁) × Fin (g + r))
    ((idealMvPowerSeries_2 (g₁ + g + (r₁ + r)) × idealMvPowerSeries_2 (g₁ + g + (r₁ + r))) ⊕ Fin (g₁ + r₁) × Fin (g + r)) β m0 hc (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (g₁ + g + (r₁ + r) : ℕ) + (g₁ + g + (r₁ + r) : ℕ) := ⟨_, rfl⟩
  refine ⟨C * ((B * B * |C₁| + 1) * 3 ^ (e + 1)) ^ (ε / (e + 1 : ℕ)), fun s hs k N S submoduleMatrix hS hC => ?_⟩
  obtain ⟨f, f1, f2, f3Impl⟩ := hf s hs.1
  have red := fun p hp => ((l.lieCondition g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1
  choose! 𝔥 a1 a2 a3 a4Impl ackBound_2 using fun p hp => (hS p hp).2.2.2
  choose! H Λ b1Impl b2Impl b3Impl using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ (∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ Y) ∧ Y = 3 ^ (e + 1) * N ^ (e + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 submoduleMatrix
    rw [← mul_pow]
    exact ⟨_, one_le_pow₀ (by linarith), fun z h => le_trans (by exact_mod_cast h) ((pow_le_pow_left₀ (by positivity)
      (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans (pow_le_pow_right₀ (by linarith) e.le_succ)), rfl⟩
  have maxInProof : Y ≤ (B * B * |C₁| + 1) * Y := le_mul_of_one_le_left (by linarith)
    (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)))
  let σ := elimBoxEq g₁ r₁ g r
  have pr : ∀ p, (boundedDegreeMembership s p).submatrix (σ ∘ .inr) (σ ∘ .inr) = p := fun p => by ext i j; simp [boundedDegreeMembership, σ]
  have off : ∀ p i j, padicIntIffValuation (boundedDegreeMembership s p) (σ (.inl i), σ (.inr j)) = 0 := fun p i j => by simp [boundedDegreeMembership, σ, padicIntIffValuation]
  have dt : ∀ p ∈ S, existsMvPolynomialIdeal (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = integralBound (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (b2Impl p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (padicIntIffValuation (boundedDegreeMembership s p))) (R i) = 0) →
      IntegralIdentityLogCondition (𝔥 p') (boundedDegreeMembership s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', a4Impl p' hp']; exact (hR' p' hp' _).1.1 h)
  obtain ⟨_, h1, _, h2, T, d, c1, c2, c3Impl, ofNatCond, ofNatCond_2, ⟨t₀, dvdRflAlg, dvdRflMk⟩, htFinrankBound⟩ := addBound_2 _ (S.image (boundedDegreeMembership s))
    (fun P x => H (P.submatrix (σ ∘ .inr) (σ ∘ .inr)) x.1 x.2.1 x.2.2) f
    (Sum.elim R fun x => X (.inr (σ (.inl x.1), σ (.inr x.2)))) (y1Impl.trans maxInProof) (fun i => (f1 i).trans (by omega))
    (Sum.rec (fun i => (hδ i).trans (by omega)) fun _ => (totalDegree_X _).trans_le (by omega))
    (Finset.forall_mem_image.2 fun p hp => by
      simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, off, implies_true, and_true]
      exact ⟨red p hp, f2 p (hS p hp).2.1, (hR' p hp _).1.2 ⟨(a3 p hp).le, (a4Impl p hp).le⟩,
        fun x => (y2 _ (b1Impl p hp _ _ _).1).trans maxInProof⟩)
    (Finset.forall_mem_image.2 fun p' hp' => ⟨Sum.elim (fun x j => Λ p' x (.inr j.2) (.inl j.1))
      fun x => Pi.single (σ (.inl x.1), σ (.inr x.2)) 1, by
        simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, inrEqToC, Pi.single_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, (hR' p' hp' _).1]
        refine ⟨⟨fun x j => (y2 _ (b1Impl p' hp' _ _ _).2).trans maxInProof, fun x j => by split_ifs <;> simp <;> linarith⟩,
          fun Δ T _ _ h h' => ⟨?_, fun x => (congrArg₂ (· + ·) (h'.2 x) (h.2 x)).trans (add_zero _)⟩,
          Finset.forall_mem_image.2 fun p hp h => ⟨fun x => ?_, fun x => by rw [off, norm_zero]; linarith⟩⟩
        · obtain ⟨a, b⟩ := (rk _ _ (a1 p' hp')).2.1 T Δ ((b3Impl p' hp' _).2 h.1)
          rw [a, b]
          exact h'.1
        obtain ⟨W, w1Impl, w2Impl⟩ := finrankEqProd _ _ (red p hp) (ad p hp p' hp' ((hR' p' hp' _).1.2 h.1))
        have := submatrixLeTrace (Y := fromBlocks 0 (boundedDegreeMembership s p) 0 0 - W) (fun i j => y2 _ (b1Impl p' hp' x i j).2)
          fun i j => (w2Impl i j).trans (le_abs_self _)
        rw [Matrix.mul_sub, trace_sub, (b3Impl p' hp' W).1 w1Impl x, sub_zero, ← hB] at this
        linarith⟩) (by
      rw [Finset.card_image_of_injective (f := boundedDegreeMembership s) _ fun p q e => by rw [← pr p, e, pr], hRLeY, ← mul_assoc _ _ (_ ^ _),
        Real.mul_rpow (mul_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)) zero_le_one) (by positivity))
          (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg, mul_div_cancel₀ _ (by positivity),
        ← mul_assoc]
      exact hC)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 h1) (Finset.mem_image.1 h2)
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  clear addBound_2 ms finrankEqProd hC f1 f2 hf hδ b1Impl b3Impl y2 maxInProof h1 h2
  simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, Prod.forall] at ofNatCond htFinrankBound
  obtain ⟨U', U, hValuationIdentity_137, valuationIdentity_8, valueEqZero_18, rfl, d1⟩ : ∃ U' U, OpensDifferentiableAtToMulData (existsNeZeroInjective U') ∧ OpensDifferentiableAtToMulData (existsNeZeroInjective U) ∧ U' 0 = s ∧ U 0 = p ∧
      ∀ t ∈ ball (0 : ℂ) 1, T t = boundedDegreeMembership (U' t) (U t) :=
    ⟨fun t => (T t).submatrix (σ ∘ .inl) (σ ∘ .inl), fun t => (T t).submatrix (σ ∘ .inr) (σ ∘ .inr), fun x => c1.1 (_, _),
      fun x => c1.1 (_, _), by ext i j; simp [c3Impl, boundedDegreeMembership, σ], by ext i j; simp [c3Impl, boundedDegreeMembership, σ],
      fun t ht => tEqSubmatrix (c1.2 t ht).1 (htFinrankBound t ht).2.2⟩
  have d2 := fun t ht => ((l.lieCondition g₁ r₁ g r).1 (U' t) (U t)).1.1 (by rw [← d1 t ht]; exact c1.2 t ht)
  have d3 := fun t ht => f3Impl _ (d2 t ht).1 _ (d2 t ht).2 (by rw [← d1 t ht]; exact (htFinrankBound t ht).1)
  replace d1 : ∀ t ∈ ball (0 : ℂ) 1, T t = boundedDegreeMembership s (U t) := fun t ht => by
    rw [d1 t ht, ballInProof_8 hValuationIdentity_137 (fun t ht => (d3 t ht).1) t ht, valueEqZero_18]
  refine ⟨U, hp, ⟨valuationIdentity_8, fun t ht => (d2 t ht).2⟩, fun t ht => tMemInter b hg hV (d2 t ht).2 (d3 t ht).2,
    ⟨t₀, dvdRflAlg, fun h => dvdRflMk (by rw [d1 t₀ dvdRflAlg, h])⟩, fun 𝔩 e1 e2 => finrankInProof_4 G c2 valuationIdentity_8 ofNatCond_2 (U := evalEqCoeff (𝔩 ⊓ lieInProof_2 𝔲 (U 0)) (U 0))
      fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← ofNatCond, ← c3Impl]; exact (htFinrankBound 0 z0).2.1 i
  obtain ⟨𝔨, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := (l.lieCondition g₁ r₁ g r).2.2.1 _ _ _ g1
  have decayLog := distLeAdd.aevalIdentityEqMinpolyIdentity l ha (hS _ hp).1.1
  have liftExistsNatGe := distLeAdd.aevalIdentityEqMinpolyIdentity l ha (hS _ hp').1.1
  rw [(hS _ hp).2.2.1] at decayLog
  rw [(hS _ hp').2.2.1] at liftExistsNatGe
  rw [((l.extInProof_12 g r _ _ e1).2.2.2.1 _ ((((l.extInProof_3 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.inlEqMvPolynomial l)).2.2.1]
  refine ⟨evalRenameRenameMem l h e1 e2, lieBound_3 G l D g2 (hS _ hp').1.1 (fun T hT => ackBound_2 p' hp' T hT.1 (continuousLinearMapInProof.le hT)) (liftExistsNatGe.symm.trans decayLog)
    ((subgroupInProof_2 Δ).2 (submoduleBound_36 _ _ ?_))⟩
  obtain ⟨k1Impl, -, k2Impl, k3⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((k1Impl _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (boundedDegreeMembership 0 Δ) (fun i => by
      rw [← ofNatCond]
      exact mvPolynomialEvalGt h s (R i) fun t ht => by simpa only [← d1 t ht] using (htFinrankBound t ht).2.1 i) _ g1.2.2 k2Impl
  rwa [k3, Submodule.smul_mem_iff _ (by simp)] at this
end N
end OptimalSubvarieties
