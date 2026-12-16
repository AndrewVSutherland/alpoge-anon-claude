import P.TranscendenceValuations.AckermannDegreeBounds.ElimSwapTop
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
variable {N L W c₀ p₀ : ℕ}
theorem subMembershipLeAck {W G U H u x : ℝ} (w : 2 ≤ W) (g : 1 ≤ G) (U1Impl : 1 ≤ U) (h : U ≤ H) (x0 : 0 ≤ x) (x2Impl : x ≤ 2) (hu : u ≤ W * H) :
    x * U + G * (U + u) ≤ G * W ^ 3 * H := by
  have a : H ≤ W * H := le_mul_of_one_le_left (by linarith) (by linarith)
  have b : W * H ≤ G * (W * H) := le_mul_of_one_le_left (by linarith) g
  have c : G * (U + u) ≤ G * (W * H + W * H) := by gcongr; linarith
  have d : 4 * (G * (W * H)) ≤ W ^ 2 * (G * (W * H)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  nlinarith
theorem logBound_20 {R n : ℕ} (r : 2 ≤ R) (h : n ≤ R + 1) : (1 + 1 / (R : ℝ)) ^ n * (n + 1) ≤ 16 * R := by
  have r' : (2 : ℝ) ≤ R := by exact_mod_cast r
  have h' : (n : ℝ) ≤ R + 1 := by exact_mod_cast h
  have a : (1 + 1 / (R : ℝ)) ^ n ≤ Real.exp 1 ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast; linarith
  have b : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul (a.trans b) (show (n : ℝ) + 1 ≤ 2 * R by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
theorem equivPermBound_2 (detMatrix : DistIdentityFiniteDimensional) {E D θ} (μ : CastMatrixCondition E p₀ D θ) (c ψ) (a b a' b' : Fin N → AlgebraicClosureCarrier) :
    μ.equivPerm_2 c ψ a b' ≤ μ.equivPerm_2 c ψ a b + μ.equivPerm_2 c ψ a' b + μ.equivPerm_2 c ψ a' b' := by
  obtain ⟨d1, d2, -⟩ := detMatrix E p₀ D θ μ
  exact (d2 _ _ _).trans (add_le_add ((d2 _ _ _).trans (add_le_add le_rfl (d1 _ _).le)) le_rfl)
def R1Impl {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (P : subalgebraInProof_9 N) (k : ℕ) (ξ η : Fin N → Ω) : Prop :=
  AlgebraicIndependentIntermediate ξ ∧ AlgebraicIndependentIntermediate η ∧ subringInProof_3 (AevalNormCondition P k) (Sum.elim ξ η)
def subringInProof_7 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (P : subalgebraInProof_9 N) (k : ℕ) (η η' : Fin N → Ω) : Prop := ∃ ξ, R1Impl P k ξ η ∧ R1Impl P k ξ η'
theorem pairIdentity_3 (int : MvPolynomialTopCondition_49) (hq : NumberFieldCondition_11) (detMatrix : DistIdentityFiniteDimensional) (evalInProof_2 : MatrixDetCondition_7) (cardDistinct : PlaceGenusCondition) (N n₀ ρ σ : ℕ) (realInProof_37 : 1 ≤ ρ) : ∃ L k₁ k₂ : ℕ, n₀ ≤ L ∧
    ∀ W c₀ p₀ (w : AddMonoidAlgebraCondition N L W c₀ p₀) (J : Type) [Fintype J] (subringInProof_20 : J → w.μ.X → AlgebraicClosureCarrier) (ψ : J → _) (P₀ : subalgebraInProof_9 N) (T k : ℕ)
    (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω], N ≤ W → mvPowerSeries_3 w.f L W w.U → mvPowerSeries_3 w.f' L W w.U → c₀ ≤ σ → T ≤ W ^ ρ →
    matrixCardIdentity (AevalNormCondition P₀ T) N → Fintype.card J ≤ W ^ σ → (∀ j, ∃ B, ExpExpSymCondition w.E (W ^ σ) (ψ j) B ∧ B ≠ 0) →
    (∀ a b, w.Dg a b → ∀ j, w.μ.equivPerm_2 (subringInProof_20 j) (ψ j) a b ≤ 0) → (∀ a b, (∃ b₀, w.Dg a b₀) → SubringLamCondition w.f' 0 n₀ b →
      computableGt_8 (fixedFieldMemIcc w.f' 0 b n₀) ≤ w.U + w.U → (∀ j, w.μ.equivPerm_2 (subringInProof_20 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ)) → P₀ a b) →
    (∀ q : colIdentityMemValuationSubring N, q ≠ 0 → q.totalDegree ≤ W ^ k₂ → ∃ a, (∃ b, w.Dg a b) ∧ eval a q ≠ 0) →
    (∀ ξ η : Fin N → Ω, R1Impl w.Dg k ξ η → BinaryPolynomialTotalDegreeCondition_2 ξ η (W ^ k₁) w.Dg) → ∀ n ≤ W ^ ρ, ∀ ξ specCommRingCat_9 η : Fin N → Ω, R1Impl w.Dg k ξ specCommRingCat_9 →
      recInl (subringInProof_7 w.Dg k) n specCommRingCat_9 η → AlgebraicIndependentIntermediate η ∧ subringInProof_3 (AevalNormCondition P₀ T) (Sum.elim ξ η) ∧ mvPowerSeries_2 ξ η (W ^ k₁) fun a b => (∃ b₀, w.Dg a b₀) →
        computableGt_8 b ≤ w.U + w.U ∧ ∀ j, w.μ.equivPerm_2 (subringInProof_20 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ) := by
  obtain ⟨c₃, evalInProof_2⟩ := totalDegreeDistinct evalInProof_2 N
  obtain ⟨diagonalInProof_6, cardDistinct⟩ := rangeGt_9 cardDistinct N
  obtain ⟨c₆, path⟩ := existsValuationSubringSubring int N
  obtain ⟨n', en⟩ : ∃ a, a = (σ + ρ + 2) * c₃ + n₀ := ⟨_, rfl⟩
  obtain ⟨c', polynomialEqMvPolynomial⟩ : ∃ a, a = ρ + 4 + (ρ * diagonalInProof_6 + 3) * 3 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ a, a = n' + (c' + 1) := ⟨_, rfl⟩
  obtain ⟨k₁, algebraMapIdentity_6⟩ : ∃ a, a = 2 * L * diagonalInProof_6 + 3 * L + 2 * n' * c₃ + σ + 3 := ⟨_, rfl⟩
  refine ⟨L, k₁, (k₁ + 3) * c₆, by omega, fun W c₀ p₀ w J _ subringInProof_20 ψ P₀ T k Ω _ _ _ hN s s' hσ hT hvImpl cd fromRowsEqMul hvSurjective bas gen r1 => ?_⟩
  haveI := w.fin
  have h := s.two
  have U1Impl := s.one
  have w2Impl : (2 : ℝ) ≤ W := by exact_mod_cast h
  have zMod_16 : ∀ {t}, ρ ≤ t → TotalDegreeTopCondition (AevalNormCondition P₀ T) (W ^ t) := fun l _ p => p.1.trans (hT.trans (powBoundInProof_11 h l))
  have hx : ∀ (a : Fin N → AlgebraicClosureCarrier) (H : ℝ), w.U ≤ H → (∀ l, affineHeightEqLogHeight (a l) ≤ H) → computableGt_8 a ≤ W * H := fun a H u l =>
    ((hq.2.1 N a).2.2 H l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by linarith))
  have totalDegreeIffEval : ∀ {f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N}, mvPowerSeries_3 f L W w.U → ∀ a, SubringLamCondition f 0 L a → computableGt_8 (fixedFieldMemIcc f 0 a L) ≤ W * (W ^ c' * w.U) →
      computableGt_8 (fixedFieldMemIcc f 0 a n') ≤ w.U + w.U := fun s a o e => s.totalDegreeIffEval (c' + 1) (by omega) (o.le eL.ge) (by
        rw [← eL, pow_succ', mul_assoc]; linarith)
  have l' : 0 + n' ≤ L := by omega
  have smImpl : ∀ {f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N}, mvPowerSeries_3 f L W w.U → ∀ a, SubringLamCondition f 0 L a → computableGt_8 (fixedFieldMemIcc f 0 a L) ≤ W * (W ^ c' * w.U) →
      subringInProof_5 (valuationBound_10 f 0 n') (w.U + w.U) a := fun s a o e => s.smImpl l' (o.le (by omega)) (totalDegreeIffEval s a o e)
  have dl : ∀ a, (∃ b, w.Dg a b) → SubringLamCondition w.f 0 L a ∧ computableGt_8 (fixedFieldMemIcc w.f 0 a L) ≤ w.U := fun a ⟨b, d⟩ =>
    ⟨(w.dg a b d).1, ((w.dg a b d).2.2 L le_rfl).1⟩
  obtain ⟨x, ex⟩ : ∃ x : ℝ, x = 1 + 1 / (W ^ ρ : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, hPowEqDivDiv⟩ : ∃ x : ℝ, x = 1 / (W ^ (σ + ρ + 2) : ℕ) := ⟨_, rfl⟩
  obtain ⟨G, hDLeG⟩ : ∃ x : ℝ, x = W ^ (ρ * diagonalInProof_6) := ⟨_, rfl⟩
  have submonoidInProof : 1 ≤ G := hDLeG ▸ one_le_pow₀ (by linarith)
  have R2Impl : (2 : ℝ) ≤ (W ^ ρ : ℕ) := by exact_mod_cast powBoundInProof_461 h realInProof_37
  have x1 : 1 ≤ x := ex ▸ le_add_of_nonneg_right (by positivity)
  have x2Impl : x ≤ 2 := by have := (div_le_one (by linarith)).2 (one_le_two.trans R2Impl); linarith
  have δ0 : 0 ≤ δ := by rw [hPowEqDivDiv]; positivity
  have naturalInProof_38 : ∀ n ≤ W ^ ρ, 3 * n * δ + δ ≤ 1 / (W ^ σ : ℕ) := fun n hn => by
    have : 3 * n + 1 ≤ W ^ (ρ + 2) := by have := powBoundInProof_461 h realInProof_37; rw [pow_add]; nlinarith [Nat.mul_le_mul h h]
    rw [← add_one_mul, hPowEqDivDiv, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast ofIsomorphicEquiv h this le_rfl (by omega)
  have n1 := fun H u => subMembershipLeAck (H := H) (u := u) w2Impl submonoidInProof U1Impl (x := x)
  have IsNoetherianRingIsAlgebraicCondition : 1 ≤ G * W ^ 3 := one_le_mul_of_one_le_of_one_le submonoidInProof (one_le_pow₀ (by linarith))
  have n2Impl : ∀ n ≤ W ^ ρ + 1, x ^ n * (n + 1) * (G * W ^ 3 * (G * W ^ 3 * (G * W ^ 3 * w.U))) ≤ W ^ c' * w.U := fun n hn => by
    have : (2 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) w2Impl 4
    refine (mul_le_mul_of_nonneg_right ((ex ▸ logBound_20 (powBoundInProof_461 h realInProof_37) hn).trans (mul_le_mul_of_nonneg_right
      (show (16 : ℝ) ≤ W ^ 4 by linarith) (by positivity))) (by positivity)).trans_eq ?_
    rw [polynomialEqMvPolynomial, hDLeG]; push_cast; ring
  generalize G * W ^ 3 = Q at n1 IsNoetherianRingIsAlgebraicCondition n2Impl
  have u1 : w.U ≤ Q * w.U := le_mul_of_one_le_left (by linarith) IsNoetherianRingIsAlgebraicCondition
  have primrecGtUnpair : Q * w.U ≤ Q * (Q * w.U) := le_mul_of_one_le_left (by linarith) IsNoetherianRingIsAlgebraicCondition
  have wittVector : Q * (Q * w.U) ≤ Q * (Q * (Q * w.U)) := le_mul_of_one_le_left (by linarith) IsNoetherianRingIsAlgebraicCondition
  have u4 : w.U ≤ W * w.U := le_mul_of_one_le_left (by linarith) (by linarith)
  have mulEqOneCommIsNilpotent : 0 ≤ x * w.U := by positivity
  have toNNRealSubmodule := n1 _ _ (u1.trans primrecGtUnpair) (by linarith) x2Impl le_rfl
  obtain ⟨H, H0, H1, H2⟩ : ∃ H : ℕ → ℝ, (∀ n, Q * (Q * (Q * w.U)) ≤ H n) ∧ (∀ n ≤ W ^ ρ + 1, H n ≤ W ^ c' * w.U) ∧
      ∀ n, x * H n + Q * (Q * (Q * w.U)) ≤ H (n + 1) := ⟨_, fun n => le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (by simp)), n2Impl, fun n => by
      have := le_mul_of_one_le_left (show 0 ≤ Q * (Q * (Q * w.U)) by linarith) (one_le_pow₀ x1 (n := n + 1))
      push_cast; rw [pow_succ] at this ⊢; linarith⟩
  have hNLeT_2 := (H0 0).trans (H1 0 (by omega))
  clear n2Impl
  generalize (W : ℝ) ^ c' * w.U = M at totalDegreeIffEval smImpl H1 hNLeT_2
  have hSupportEqSumLeCardNsmul : W * (Q * (Q * w.U)) ≤ W * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hAddEqProd : W * w.U ≤ W * (Q * (Q * w.U)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have H3Impl : ∀ n u, u ≤ W * (Q * (Q * w.U)) → x * H n + G * (w.U + u) ≤ H (n + 1) := fun n u hu => by
    linarith [H2 n, mul_le_mul_of_nonneg_left (add_le_add (le_refl w.U) hu) (zero_le_one.trans submonoidInProof)]
  let Pt : ℝ → ℝ → subalgebraInProof_9 N := fun t β a b => (∃ b₀, w.Dg a b₀) ∧ SubringLamCondition w.f' 0 L b ∧ (∀ l, affineHeightEqLogHeight (fixedFieldMemIcc w.f' 0 b L l) ≤ t) ∧
    ∀ j, w.μ.equivPerm_2 (subringInProof_20 j) (ψ j) a b ≤ β
  have d := s.powLeValuationBound l'
  have d' := univIdentitySupIdentityEq h d.2 (b := c₃) le_rfl
  have exs : ∀ (ξ η : Fin N → Ω) (t β : ℝ), w.U ≤ t → t ≤ M → β ≤ 1 / (W ^ σ : ℕ) → AlgebraicIndependentIntermediate ξ → AlgebraicIndependentIntermediate η → BinaryPolynomialTotalDegreeCondition_2 ξ η (W ^ k₁) (Pt t β) →
      subringInProof_3 (AevalNormCondition P₀ T) (Sum.elim ξ η) ∧ mvPowerSeries_2 ξ η (W ^ k₁) fun a b => SubringLamCondition w.f' 0 L b ∧
        (∀ l, affineHeightEqLogHeight (fixedFieldMemIcc w.f' 0 b L l) ≤ x * t + G * (w.U + computableGt_8 (fixedFieldMemIcc w.f 0 a L))) ∧ (computableGt_8 (fixedFieldMemIcc w.f 0 a L) ≤ W * M →
          (∀ l, affineHeightEqLogHeight (fixedFieldMemIcc w.f' 0 b L l) ≤ M) → ∀ j, w.μ.equivPerm_2 (subringInProof_20 j) (ψ j) a b ≤ β + δ) := fun ξ η t β t1 t2 b1Impl i i' g => by
    have constantCoeffEqAdd : ∀ a b, Pt t β a b → computableGt_8 (fixedFieldMemIcc w.f' 0 b L) ≤ W * M := fun a b p => hx _ M (t1.trans t2) fun l => (p.2.2.1 l).trans t2
    have o := (g.mono (fun a b p => bas a b p.1 (p.2.1.le (by omega)) (s'.inlLeExp (by linarith) l' (p.2.1.le (by omega))
      (totalDegreeIffEval s' b p.2.1 (constantCoeffEqAdd a b p)) (by omega)) fun j => (p.2.2.2 j).trans b1Impl) (hT.trans (powBoundInProof_11 h (by omega)))).on
    refine ⟨o, ((cardDistinct _ _ _ L W L ρ w.U t Ω ξ η s s' (w.valuationBoundIdentity_39 (by omega)) le_rfl realInProof_37 (by omega) (by linarith) (zMod_16 le_rfl)
      (hvImpl.topElim i o) i (hvImpl.eq i i' o ▸ sInclusion _) (g.mono (fun a b p => ⟨(dl a p.1).1, p.2.1, (dl a p.1).2, p.2.2.1⟩)
        (powBoundInProof_11 h (by omega)))).depGt (evalInProof_2 _ _ _ _ w.μ _ _ Ω ξ η (W ^ (σ + ρ + 2)) _ β J subringInProof_20 ψ (powBoundInProof_461 h (by omega))
      ((univIdentitySupIdentityEq h le_rfl (by omega)).trans d.1) (w.valuationBoundIdentity_39 l') (w.hFinrankBound_2.1.trans (Nat.le_self_pow (by omega) W)) (by linarith)
      (w.hU2Impl h (by omega)) i (fun j => (fromRowsEqMul j).imp fun B ⟨⟨A, a1, a2, a3, a4Impl, ackBound_2⟩, n⟩ => ⟨⟨A, a1, a2,
        a3.trans (powBoundInProof_11 h (by omega)), a4Impl.trans (powBoundInProof_11 h (by omega)), ackBound_2⟩, mt (algebraicIndependent_iff.1 i' B) n⟩)
      (g.mono (fun a b p => ⟨smImpl s a (dl a p.1).1 (by linarith [(dl a p.1).2]), smImpl s' b p.2.1 (constantCoeffEqAdd a b p), p.2.2.2⟩)
        (d'.trans (powBoundInProof_11 h (by omega)))))).mono (fun a b ⟨p, q⟩ => ⟨p.2.1, by rw [ex, hDLeG]; exact p.2.2, fun y z =>
          hPowEqDivDiv ▸ q (smImpl s a p.1 y) (smImpl s' b p.2.1 (hx _ M (t1.trans t2) z))⟩) (singleEqMul h le_rfl (ofIsomorphicEquiv h cd d' le_rfl) (by omega))⟩
  have g0Impl : ∀ (ξ η : Fin N → Ω) t β, w.U ≤ t → 0 ≤ β → R1Impl w.Dg k ξ η → BinaryPolynomialTotalDegreeCondition_2 ξ η (W ^ k₁) (Pt t β) := fun ξ η t β a b r =>
    (r1 ξ η r).mono (fun x y p => ⟨⟨y, p⟩, (w.dg _ _ p).2.1, fun l => ((hq.2.1 N _).2.1 l).trans
      (((w.dg _ _ p).2.2 L le_rfl).2.1.trans a), fun j => (hvSurjective _ _ p j).trans b⟩) le_rfl
  have e0 := fun (ξ η : Fin N → Ω) (r : R1Impl w.Dg k ξ η) => exs ξ η w.U 0 le_rfl (by linarith) (by positivity) r.1 r.2.1
    (g0Impl ξ η _ _ le_rfl le_rfl r)
  have main : ∀ n ≤ W ^ ρ, ∀ ξ specCommRingCat_9 η : Fin N → Ω, R1Impl w.Dg k ξ specCommRingCat_9 → recInl (subringInProof_7 w.Dg k) n specCommRingCat_9 η →
      AlgebraicIndependentIntermediate η ∧ BinaryPolynomialTotalDegreeCondition_2 ξ η (W ^ k₁) (Pt (H n) (3 * n * δ)) := fun n => by
    have base : ∀ n (ξ η : Fin N → Ω), R1Impl w.Dg k ξ η → AlgebraicIndependentIntermediate η ∧ BinaryPolynomialTotalDegreeCondition_2 ξ η (W ^ k₁) (Pt (H n) (3 * n * δ)) := fun n ξ η r =>
      ⟨r.2.1, g0Impl ξ η _ _ (by linarith [H0 n]) (by positivity) r⟩
    induction n with
    | zero => rintro - ξ η _ r rfl; exact base 0 ξ η r
    | succ n ih =>
      rintro hn ξ specCommRingCat_9 η r (rfl | ⟨η₁, ⟨finiteIndexInProof, r', r''⟩, p⟩)
      · exact base _ ξ specCommRingCat_9 r
      obtain ⟨i, g⟩ := ih (by omega) finiteIndexInProof η₁ η r'' p
      obtain ⟨oneMemPow, s1⟩ := e0 ξ specCommRingCat_9 r
      obtain ⟨powBoundInProof, s2⟩ := e0 finiteIndexInProof specCommRingCat_9 r'
      obtain ⟨oneBound, s3Impl⟩ := exs finiteIndexInProof η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [naturalInProof_38 n (by omega)]) r'.1 i g
      have s4Impl := (cardDistinct _ _ _ L W L ρ w.U w.U Ω specCommRingCat_9 finiteIndexInProof s' s (w.valuationBoundIdentity_39 (by omega)).symm le_rfl realInProof_37 (by omega) (by linarith)
        (by rintro _ ⟨q, hq, rfl⟩; exact (totalDegree_rename_le _ _).trans (zMod_16 le_rfl q hq)) (hvImpl.topElim r'.1 powBoundInProof).swap r.2.1
        (hvImpl.eq r'.1 r.2.1 powBoundInProof ▸ sInclusion _) ((r1 _ _ r').swap.mono (fun b a p => ⟨(w.dg _ _ p).2.1, (w.dg _ _ p).1,
          ((w.dg _ _ p).2.2 L le_rfl).2.1, fun l => ((hq.2.1 N _).2.1 l).trans (dl a ⟨b, p⟩).2⟩) (powBoundInProof_11 h (by omega)))).swap
      rw [← ex, ← hDLeG] at s4Impl
      have kkImpl : W ^ k₁ ≤ W ^ (k₁ + 1) := powBoundInProof_11 h (by omega)
      refine ⟨i, (path (W ^ (k₁ + 3)) (W ^ (k₁ + 1)) _ _ Ω ξ specCommRingCat_9 finiteIndexInProof η _ _ _ _ (powBoundInProof_461 h (by omega)) (zMod_16 (by omega))
        ((add_assoc _ _ _).trans_le (singleEqMul h (singleEqMul h le_rfl le_rfl (c := k₁ + 2) (by omega))
          (singleEqMul h le_rfl le_rfl (c := k₁ + 2) (by omega)) (by omega))) hvImpl r.1 r.2.1 r'.1 i oneMemPow powBoundInProof oneBound
        (s1.mono (fun _ _ p => p) kkImpl) ((s2.depGt s4Impl).mono (fun _ _ p => p) (singleEqMul h le_rfl le_rfl (by omega)))
        (s3Impl.mono (fun _ _ p => p) kkImpl) fun q a b => gen q a (b.trans_eq (pow_mul _ _ _).symm)).mono
        (fun a b' ⟨D, b, a', p1, ⟨p2, primrecGtPair⟩, p3Impl⟩ => ?_) le_rfl⟩
      have y0Impl := (dl a D).2
      have y1Impl := fun l => (p1.2.1 l).trans (n1 _ _ le_rfl (by linarith) x2Impl (y0Impl.trans u4))
      have y2 := hx _ _ (u1.trans primrecGtUnpair) fun l => (primrecGtPair.2.2 l).trans (n1 _ _ u1 (by linarith) x2Impl (hx _ _ u1 y1Impl))
      have hRLeY := fun l => (p3Impl.2.1 l).trans (H3Impl n _ y2)
      have maxInProof := fun l => (y1Impl l).trans (show _ ≤ M by linarith)
      refine ⟨D, p3Impl.1, hRLeY, fun j => (equivPermBound_2 detMatrix _ _ _ a b a' b').trans ?_⟩
      have := p1.2.2 (by linarith) maxInProof j
      have := p2.2.2 (by linarith) maxInProof j
      have := p3Impl.2.2 (by linarith) (fun l => (hRLeY l).trans (H1 _ (by omega))) j
      push_cast; linarith
  intro n hn ξ specCommRingCat_9 η r p
  obtain ⟨i, g⟩ := main n hn ξ specCommRingCat_9 η r p
  obtain ⟨o, t⟩ := exs ξ η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [naturalInProof_38 n hn]) r.1 i g
  refine ⟨i, o, t.mono (fun a b p D => ?_) le_rfl⟩
  have y0Impl := (dl a D).2
  have hRLeY := fun l => (p.2.1 l).trans ((H3Impl n _ (by linarith)).trans (H1 _ (by omega)))
  exact ⟨(smImpl s' b p.1 (hx _ M (by linarith) hRLeY)).2.1, fun j => (p.2.2 (by linarith) hRLeY j).trans (naturalInProof_38 n hn)⟩

end ProjectiveDynamics.K
