import P.SiegelThetaBounds.ThetaMapImages.EmptyISupNonneg
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField

def PostCarrier (W : Finset ℕ → Prop) (n : ℕ) (b : ℝ) (𝒬 : Finset ℕ) : Prop :=
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ n ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ b ∧ ∀ s ∈ ℱ, W s
namespace PostCarrier
variable {W W' : Finset ℕ → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : Finset ℕ}
theorem ackMembership (h : W 𝒬) : PostCarrier W 1 0 𝒬 := ⟨{𝒬}, by simp, by simp, by simpa⟩
theorem aevalIff (h : ∑ p ∈ 𝒬, Real.log p ≤ b) : PostCarrier W 0 b 𝒬 := ⟨∅, le_rfl, by simpa using h, by simp⟩
theorem mono (h : PostCarrier W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : PostCarrier W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, y.trans f, fun s a => w s (z s a)⟩
theorem mvPolynomialNeAeval_2 {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (n : ι → ℕ) (b : ι → ℝ) (b0Impl : ∀ i, 0 ≤ b i) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → PostCarrier W (n i) (b i) s) : PostCarrier W (∑ i, n i) (∑ i, b i) 𝒬 := by
  classical
  choose F x y z using fun i => show PostCarrier W (n i) (b i) (𝒬.filter (R i)) from (𝒬.filter (R i)).eq_empty_or_nonempty.elim
    (fun e => (aevalIff (by simpa [e] using b0Impl i)).mono (fun _ => id) (Nat.zero_le _) le_rfl)
    fun e => o i _ e fun p a => (Finset.mem_filter.1 a).2
  refine ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => x i),
    valuationIdentity_6 (fun i p => p ∈ 𝒬.filter (R i) \ (F i).sup id) b _ (fun p a => ?_) fun i s a => (Finset.sum_le_sum_of_subset_of_nonneg a
      fun p _ _ => Real.log_natCast_nonneg p).trans (y i), fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
  obtain ⟨a, c⟩ := Finset.mem_sdiff.1 a
  exact (h p a).imp fun i d => Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨a, d⟩,
    fun e => c (Finset.sup_mono (f := id) (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)) e)⟩
theorem cardInProof_36 {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (b0Impl : 0 ≤ b) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → PostCarrier W n b s) : PostCarrier W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  simpa using mvPolynomialNeAeval_2 R (fun _ => n) (fun _ => b) (fun _ => b0Impl) h o
theorem instLogDetMax_2 (R : ℕ → Prop) (b0Impl : 0 ≤ b) (b1Impl : 0 ≤ b') (o : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ 𝒬 ∧ R p) → ∑ p ∈ s, Real.log p ≤ b)
    (o' : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p ∈ 𝒬 ∧ ¬ R p) → PostCarrier W n b' s) : PostCarrier W n (b + b') 𝒬 := by
  simpa using mvPolynomialNeAeval_2 (W := W) (𝒬 := 𝒬) (fun (t : Bool) p => cond t (p ∈ 𝒬 ∧ R p) (p ∈ 𝒬 ∧ ¬ R p)) (cond · 0 n) (cond · b b')
    (Bool.forall_bool.2 ⟨b1Impl, b0Impl⟩) (fun p a => (em (R p)).elim (fun r => ⟨true, a, r⟩) fun r => ⟨false, a, r⟩)
    (Bool.forall_bool.2 ⟨o', fun s _ a => aevalIff (o s a)⟩)
theorem infinitePlaceLeLogHeight (h : PostCarrier W n b 𝒬) {B : ℝ} (constantZeroImpl : 0 ≤ B) (w : ∀ s, W s → ∑ p ∈ s, Real.log p ≤ B) :
    ∑ p ∈ 𝒬, Real.log p ≤ b + n * B := by
  obtain ⟨F, x, y, z⟩ := h
  have l := fun {s t : Finset ℕ} (a : s ⊆ t) => Finset.sum_le_sum_of_subset_of_nonneg a fun p _ _ => Real.log_natCast_nonneg p
  have := valuationIdentity_6 (ι := Option F) (fun i p => p ∈ i.elim (𝒬 \ F.sup id) (·.1)) (·.elim b fun _ => B) 𝒬 (fun p a => by
      by_cases c : p ∈ F.sup id
      exacts [let ⟨s, d, e⟩ := Finset.mem_sup.1 c; ⟨some ⟨s, d⟩, e⟩, ⟨none, Finset.mem_sdiff.2 ⟨a, c⟩⟩])
    (Option.forall.2 ⟨fun s a => (l a).trans y, fun t s a => (l a).trans (w _ (z _ t.2))⟩)
  simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at this
  exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 x) constantZeroImpl))
end PostCarrier

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (m₀ m c : ℕ)
def submoduleResidueField (B : ℕ) (η : ℝ) (y : MatrixMvPolynomialCondition D.n ℝ) (v : FlipCondition D.n ℤ) (s : Finset ℕ) : Prop :=
  ∃ (I : CardZModCondition C m) (x : _) (k' : snocLast) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ RelativeInequalityAt I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ B ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ B * (η + 1) ∧
    ∀ P', B ≤ P' → Is I P' y' ∧ PrimeValuationCondition I ζ m₀ c P' x y' v s w
variable {C ζ m₀ m c}
theorem submoduleResidueField.mono {B B' c' : ℕ} {η : ℝ} {y v s} (h : submoduleResidueField C ζ m₀ m c B η y v s) (hValuePos_3 : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    submoduleResidueField C ζ m₀ m c' B' η y v s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, a4Impl.trans e, ackBound_2.trans (by gcongr), fun P p => (ackBound_3 P (e.trans p)).imp_right fun g =>
    ⟨g.1, fun l Y Λ b1Impl b2Impl b3Impl => ?_⟩⟩
  obtain ⟨N, v', d1, d2, d3⟩ := g.2 l Y Λ b1Impl b2Impl b3Impl
  exact ⟨N, v', d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
abbrev submoduleSubmoduleZMod (r : ℕ) (E : Type) := Bool ⊕ Bool ⊕ Bool × Fin r ⊕ Fin r ⊕ Finset (Fin r) ⊕ E
def elimCond {E : Type} (e : submoduleSubmoduleZMod (C.r 3) E ↪ Fin m) (c₀ : Fin (C.r 3)) (t : Bool) : CardZModCondition C m :=
  ⟨e (.inl true), e (.inl false), fun j => e (.inr (.inl j)), fun j c => e (.inr (.inr (.inl (j, c)))),
    fun c => e (.inr (.inr (.inr (.inl c)))), fun T => e (.inr (.inr (.inr (.inr (.inl T))))), c₀, t⟩
theorem imLmEqReLm {E F : Type} [Zero F] (e : submoduleSubmoduleZMod (C.r 3) E ↪ Fin m) (c₀ t) (z ω : F) (χ : Bool → F) (u : Bool → Fin (C.r 3) → F)
    (ρ : Fin (C.r 3) → F) (μ : Finset (Fin (C.r 3)) → F) (ε : E → F) : ∃ y : Fin m → F, y (elimCond e c₀ t).z = z ∧ y (elimCond e c₀ t).ζ = ω ∧
    (∀ j, y ((elimCond e c₀ t).χ j) = χ j) ∧ (∀ j c, y ((elimCond e c₀ t).u j c) = u j c) ∧ (∀ c, y ((elimCond e c₀ t).ρ c) = ρ c) ∧
    (∀ T, y ((elimCond e c₀ t).μ T) = μ T) ∧ (∀ a, y (e (.inr (.inr (.inr (.inr (.inr a)))))) = ε a) ∧ ∀ W : F → Prop, W 0 → W z → W ω →
      (∀ j, W (χ j)) → (∀ j c, W (u j c)) → (∀ c, W (ρ c)) → (∀ T, W (μ T)) → (∀ a, W (ε a)) → ∀ i, W (y i) := by
  have h := e.injective.extend_apply (Sum.elim (cond · z ω) (Sum.elim χ (Sum.elim (fun p => u p.1 p.2) (Sum.elim ρ (Sum.elim μ ε))))) 0
  refine ⟨_, h _, h _, fun _ => h _, fun _ _ => h _, fun _ => h _, fun _ => h _, fun _ => h _, fun W finsuppStrictBound w1Impl w2Impl submoduleExpSym submoduleInProof_20 hValuationEqMax mvPolynomialEval valuationMapAddEqOfLtLeftEq i => ?_⟩
  by_cases c : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := c
    rw [h]
    rcases j with (_ | _) | j | j | j | j | j
    exacts [w2Impl, w1Impl, submoduleExpSym _, submoduleInProof_20 _ _, hValuationEqMax _, mvPolynomialEval _, valuationMapAddEqOfLtLeftEq _]
  · rw [Function.extend_apply' _ _ _ c]; exact finsuppStrictBound
theorem existsMvPolynomialMonic {k y η} (h : C.DerivationMvPolynomialCondition k y η) {c₀} (n0 : C.θ 3 y c₀ ≠ 0) : ∃ s ∈ k, s ≠ 0 ∧ IsOpenAnalyticOnNhdCondition η s ∧ ∀ c, IsOpenAnalyticOnNhdCondition η (s * totalDegreeEqAeval (C.θ 3) c₀ y c) := by
  obtain ⟨-, s, s0, h⟩ := h
  exact ⟨_, (h c₀).1, mul_ne_zero s0 n0, (h c₀).2, fun c => by rw [totalDegreeEqAeval, mul_assoc, mul_div_cancel₀ _ n0]; exact (h c).2⟩

theorem addBoundCls_2 : IsConnectedCondition_2 := by
  intro addBound_3 hasDerivAtEqEta cls s1 s2 S aevalIff_3 smImpl evalMemMul D
  obtain ⟨ζ, m₀, z, smImpl⟩ := smImpl D
  choose m c sp using fun t => (show arithmeticActionSubring t by cases t; exacts [s2, s1]) D _ ζ z m₀ (aevalIff_3 D)
  choose e he using fun t => cls D _ ζ z m₀ (m t) (c t) (evalMemMul D) smImpl
  choose d hd using fun t => ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow (c t)).add (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const 1)).add
    ((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow (c t)).mul ((((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow (c t)).mul (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.pow (c t))).mul SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl).pow (e t)))
  refine ⟨4 * (d false + d true) + 1, fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun evalEqOne s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((addBound_3 D U y (PureShimura.L.submoduleSpanInduction a1)).2.1 N).1 den
  have submoduleMatrix : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have analyticAtInProof := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have hValuePos_3 := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have BinaryPolynomialImpl : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := valuationIdentity_6 (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (notInPrime (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, IsAlgebraicValuationCondition O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPositionImpl (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ notInPrime (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, ackBound_6, n⟩ := hasDerivAtEqEta k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, ackBound_6, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr BinaryPolynomialImpl hk hq
    have hd := hd t P BinaryPolynomialImpl
    have IsNoetherianRingIsAlgebraicCondition : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd IsNoetherianRingIsAlgebraicCondition
    have rangeCast := Nat.mul_le_mul IsNoetherianRingIsAlgebraicCondition IsNoetherianRingIsAlgebraicCondition
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P rangeCast
    have primrecGtUnpair : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos IsNoetherianRingIsAlgebraicCondition (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have valuationSubringInProof_4 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 IsNoetherianRingIsAlgebraicCondition
    have finsuppStrictBound : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := PostCarrier.infinitePlaceLeLogHeight (W := submoduleResidueField (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩
        refine ((he t I x k' y' U N _ v r w b1Impl (pointSubmoduleLePow _ primrecGtUnpair).1 b2Impl ⟨a1, a2⟩ pr (BinaryPolynomialImpl.trans u1) (b3Impl.trans primrecGtUnpair)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (pointSubmoduleLePow _ primrecGtUnpair).2).resolve_left fun h => evalEqOne (natDegreeScaleRoots h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have e3Impl : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith

end PureShimura.H.U
